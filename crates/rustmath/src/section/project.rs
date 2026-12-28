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

pub(super) struct Prepared {
    pub projected: Session,
    pub terms: Vec<Expr>,
    pub coordinate: Option<usize>,
    pub variable: String,
    pub system: Option<Expr>,
    pub trail: super::build::Trail,
}

fn parameter<'a>(
    request: &'a Request,
    projection: &Projection,
    start: Option<&super::cover::Start>,
) -> Result<(Option<usize>, &'a str)> {
    let j = match projection {
        Projection::Affine { space, rank } => axis(request, space, rank)?,
        Projection::Graph { coordinate, .. } => start.map_or(*coordinate, |s| s.coordinate),
        Projection::Plane { .. } => return Ok((None, super::plane::parameter(request)?)),
    };
    Ok((Some(j), &request.variables[j]))
}

pub(super) fn substitute<'a>(
    s: &Session,
    request: &'a Request,
    equation: &'a Expr,
    projection: &Projection,
    inputs: &[Expr],
    start: Option<&super::cover::Start>,
    b: &mut Budget,
) -> Result<Prepared> {
    let (j, name) = parameter(request, projection, start)?;
    let mut arena = Builder::new()?;
    let t = arena.user(name, b)?;
    let mut symbols = BTreeMap::new();
    b.reserve(request.variables.len().saturating_mul(96))?;
    let (restriction, trail) = match projection {
        Projection::Graph { bindings, .. } => {
            symbols.insert(name, t);
            let mut state = super::build::BuilderState {
                expr: equation,
                request,
                parameter: j.ok_or(Error::Invariant("missing graph parameter"))?,
                arena: &mut arena,
                symbols: &mut symbols,
                turns: vec![],
            };
            let (id, trail) = state.instantiate(bindings, start, b)?;
            (Some(id), trail)
        }
        Projection::Plane { proof } => {
            let id = super::plane::chart(request, proof, name, &mut arena, &mut symbols, b)?;
            (Some(id), super::build::Trail::default())
        }
        Projection::Affine { space, .. } => {
            let restriction = affine_chart(space, request, name, t, &mut arena, &mut symbols, b)?;
            (restriction, super::build::Trail::default())
        }
    };
    let mut projected = Session::new(s.context.mode(), s.context.profile());
    projected.variable = Some(Arc::from(name));
    let premises = s.context.assumptions();
    b.reserve((inputs.len() + premises.len()).saturating_mul(size_of::<Id>() + size_of::<Expr>()))?;
    let roots = inputs
        .iter()
        .chain(premises)
        .map(|x| arena.import_with(x, &symbols, b))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let graph = arena.freeze(t)?;
    let (main, conditions) = roots.split_at(inputs.len());
    for id in conditions
        .iter()
        .copied()
        .chain(restriction)
        .chain(trail.guards.iter().copied())
    {
        projected = projected.assuming_expr(graph.at(id)?, b)?;
    }
    let expressions = main
        .iter()
        .map(|id| graph.at(*id))
        .collect::<std::result::Result<_, _>>()?;
    b.reserve(name.len())?;
    Ok(Prepared {
        projected,
        terms: expressions,
        coordinate: j,
        variable: name.to_owned(),
        system: restriction.map(|id| graph.at(id)).transpose()?,
        trail,
    })
}

fn affine_chart<'a>(
    space: &Report,
    request: &'a Request,
    name: &str,
    t: Id,
    arena: &mut Builder,
    symbols: &mut BTreeMap<&'a str, Id>,
    b: &mut Budget,
) -> Result<Option<Id>> {
    for (i, key) in request.variables.iter().enumerate() {
        let p = coordinate(space, i, b)?.to_expr(name, b)?;
        symbols.insert(key.as_str(), arena.import(&p, b)?);
    }
    // Never substitute into the equation selecting a singleton.
    Ok(match space {
        Report::Empty => Some(arena.call(op::NE, &[t, t], b)?),
        Report::Affine { directions, .. } if directions.is_empty() => {
            Some(arena.call(op::EQ, &[t, symbols[name]], b)?)
        }
        _ => None,
    })
}

pub(super) fn poly(xs: &[String], b: &mut Budget) -> Result<Poly> {
    b.reserve(xs.len().saturating_mul(size_of::<Rational>()))?;
    Ok(Poly::from_coefficients(
        xs.iter()
            .map(|x| coefficient(x, b))
            .collect::<Result<_>>()?,
    ))
}

pub(super) fn graph_value(c: &Coordinate, b: &mut Budget) -> Result<Fraction> {
    let p = Fraction::polynomial(poly(&c.numerator, b)?);
    let q = Fraction::polynomial(poly(&c.denominator, b)?);
    Ok(p.combine(Binary::Divide, &q, b)?)
}

impl CheckedSection {
    /// Recover a point of the original system, including all its equations
    /// and denominators, before the caller's extra premises or objective.
    pub fn lift(&self, t: &ExactReal, b: &mut Budget) -> Result<Option<Vec<ExactReal>>> {
        self.conclusion().single()?;
        self.lift_on(0, t, b)
    }

    /// Lift a value of the parameter of one selected chart. Indices start at zero.
    pub fn lift_on(
        &self,
        chart: usize,
        t: &ExactReal,
        b: &mut Budget,
    ) -> Result<Option<Vec<ExactReal>>> {
        let c = self.certificate();
        let report = &self
            .conclusion()
            .charts()
            .get(chart)
            .ok_or(Error::Invalid("unknown section chart"))?
            .checked;
        let i = crate::values::cell_index(&self.grid(chart)?.points, t, b)?;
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
                (Projection::Graph { .. } | Projection::Plane { .. }, Some(values)) => {
                    graph_value(&values[j], b)?
                }
                _ => return Err(Error::Invariant("missing section coefficients")),
            };
            let y = f
                .value_at(&t.0, b)?
                .ok_or(Error::Invariant("undefined coordinate on checked locus"))?;
            vector.push(ExactReal(y));
        }
        Ok(Some(vector))
    }

    /// One verified counterexample in the original coordinates.
    pub fn counterexample_point(&self, b: &mut Budget) -> Result<Option<Vec<ExactReal>>> {
        Ok(self.counterexample_on(b)?.map(|(_, p)| p))
    }

    pub(crate) fn counterexample_on(
        &self,
        b: &mut Budget,
    ) -> Result<Option<(usize, Vec<ExactReal>)>> {
        b.check()?;
        for (i, c) in self.conclusion().charts().iter().enumerate() {
            b.work(1)?;
            let Outcome::Real(r) = c.outcome() else {
                continue;
            };
            let Decision::Counterexample { cell } = r.decision else {
                continue;
            };
            let t = match &r.cells[cell].location {
                Location::Interior { sample } => coefficient(sample, b)?.into(),
                Location::Boundary { index } => self.parameter(i, *index, b)?,
            };
            return Ok(Some((i, self.vector(i, &t, b)?)));
        }
        Ok(None)
    }

    /// All original-coordinate solutions, in chart and parameter order.
    /// An interval of solutions returns `None`. An empty set returns `Some([])`.
    pub fn finite_solutions(&self, b: &mut Budget) -> Result<Option<Vec<Vec<ExactReal>>>> {
        let c = self.conclusion();
        if self.statement().goal != (Task::Real { goal: Goal::Solve })
            || c.status() != Status::Certified
        {
            return Err(Error::Invalid("requires a certified solve result"));
        }
        let mut points = Vec::new();
        for (i, chart) in c.charts().iter().enumerate() {
            let Outcome::Real(r) = chart.outcome() else {
                return Err(Error::Invariant("no truth set"));
            };
            b.work(r.cells.len() as u64)?;
            let hits =
                r.cells.iter().enumerate().filter_map(|(j, cell)| {
                    (cell.admitted && cell.left == State::True).then_some(j)
                });
            if !self.extend(i, hits, &mut points, b)? {
                return Ok(None);
            }
        }
        Ok(Some(points))
    }

    pub fn finite_minimizers(&self, b: &mut Budget) -> Result<Option<Vec<Vec<ExactReal>>>> {
        self.winners(true, b)
    }

    pub fn finite_maximizers(&self, b: &mut Budget) -> Result<Option<Vec<Vec<ExactReal>>>> {
        self.winners(false, b)
    }

    fn winners(&self, minimum: bool, b: &mut Budget) -> Result<Option<Vec<Vec<ExactReal>>>> {
        let c = self.conclusion();
        b.check()?;
        let mut points = Vec::new();
        for &i in c.winners(minimum)? {
            let Outcome::Bounds(r) = c.charts()[i].outcome() else {
                return Err(Error::Invariant("no range"));
            };
            let hits = if minimum { &r.minima } else { &r.maxima };
            if !self.extend(i, hits.iter().copied(), &mut points, b)? {
                return Ok(None);
            }
        }
        Ok(Some(points))
    }

    fn grid(&self, i: usize) -> Result<&math_cert::real::Witness> {
        self.certificate()
            .chart(i)
            .map(|p| p.0)
            .ok_or(Error::Invalid("unknown section chart"))
    }

    pub(crate) fn parameter(
        &self,
        chart: usize,
        index: usize,
        b: &mut Budget,
    ) -> Result<ExactReal> {
        let point = self
            .grid(chart)?
            .points
            .get(index)
            .ok_or(Error::Invariant("missing coordinate witness"))?;
        ExactReal::from_point(point, b)
    }

    pub(crate) fn vector(
        &self,
        chart: usize,
        t: &ExactReal,
        b: &mut Budget,
    ) -> Result<Vec<ExactReal>> {
        self.lift_on(chart, t, b)?
            .ok_or(Error::Invariant("no lift for a checked point"))
    }

    fn extend(
        &self,
        chart: usize,
        cells: impl Iterator<Item = usize> + Clone,
        points: &mut Vec<Vec<ExactReal>>,
        b: &mut Budget,
    ) -> Result<bool> {
        b.check()?;
        if cells.clone().any(|i| i % 2 == 0) {
            return Ok(false);
        }
        for i in cells {
            b.reserve(size_of::<Vec<ExactReal>>())?;
            let t = self.parameter(chart, i / 2, b)?;
            points.push(self.vector(chart, &t, b)?);
        }
        Ok(true)
    }
}
