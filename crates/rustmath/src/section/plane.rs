//! Parametrize a finite simultaneous polynomial system. This search is
//! used only after the simpler graph covers have been exhausted.
use super::{
    SectionSpace,
    build::BuilderState,
    graph::{self, NO_GRAPH},
    pivot, project,
};
use crate::{Budget, Error, Expr, Rational, Result, bind::coefficients};
use math_algebra::{PlaneShape, Poly, interpolate_consecutive, separate_plane};
use math_cert::{
    linear::Request,
    real::section::{Plane, Projection},
};
use math_kernel::{Builder, Id, op};
use std::collections::BTreeMap;

fn encode(rows: Vec<Vec<Poly>>, b: &mut Budget) -> Result<Vec<Vec<Vec<String>>>> {
    b.reserve(rows.len().saturating_mul(size_of::<Vec<Vec<String>>>()))?;
    rows.into_iter()
        .map(|mut row| {
            b.work(row.len() as u64)?;
            while row.last().is_some_and(Poly::is_zero) {
                row.pop();
            }
            b.reserve(row.len().saturating_mul(size_of::<Vec<String>>()))?;
            row.iter()
                .map(|p| coefficients(p.coefficients(), b))
                .collect()
        })
        .collect()
}

fn certificate(a: PlaneShape, b: &mut Budget) -> Result<Projection> {
    b.reserve(size_of::<Plane>())?;
    Ok(Projection::Plane {
        proof: Box::new(Plane {
            shear: a.shear,
            eliminant: coefficients(a.eliminant.coefficients(), b)?,
            ordinate: coefficients(a.ordinate.coefficients(), b)?,
            power: a.power,
            eliminate: encode(a.eliminate, b)?,
            recover: encode(a.recover, b)?,
        }),
    })
}

pub(super) fn propose(request: &Request, expr: &Expr, b: &mut Budget) -> Result<Projection> {
    let [x, y] = request.variables.as_slice() else {
        return Err(NO_GRAPH);
    };
    let n = graph::rows(&request.input.terms)?.len();
    if n < 2 || !pivot::polynomial_system(&request.input.terms, b)? {
        return Err(NO_GRAPH);
    }
    let mut arena = Builder::new()?;
    let t = arena.user(x, b)?;
    b.reserve(n.saturating_mul(size_of::<Vec<Poly>>()) + 192)?;
    let mut symbols = BTreeMap::from([(x.as_str(), t)]);
    let mut state = BuilderState {
        expr,
        request,
        parameter: 0,
        arena: &mut arena,
        symbols: &mut symbols,
        turns: vec![],
    };
    let mut rows = Vec::with_capacity(n);
    for j in 0..n {
        let samples = state.ordinate_samples(j, y, b)?;
        b.reserve(samples.len().saturating_mul(size_of::<Poly>()))?;
        let mut row = Vec::with_capacity(samples.len());
        for v in samples {
            if !v.denominator().is_one() || v.guards().next().is_some() {
                return Err(NO_GRAPH);
            }
            row.push(v.numerator().clone());
        }
        interpolate_consecutive(&mut row, b)?;
        rows.push(row);
    }
    certificate(separate_plane(&rows, b)?.ok_or(NO_GRAPH)?, b)
}

pub(super) fn parameter(request: &Request) -> Result<&'static str> {
    ["t", "s", "z"]
        .into_iter()
        .find(|t| request.variables.iter().all(|v| v != t))
        .ok_or(Error::Invariant("no fresh plane coordinate"))
}

pub(super) fn chart<'a>(
    request: &'a Request,
    proof: &Plane,
    name: &str,
    arena: &mut Builder,
    symbols: &mut BTreeMap<&'a str, Id>,
    b: &mut Budget,
) -> Result<Id> {
    let y = project::poly(&proof.ordinate, b)?;
    let x = Poly::variable().sub(&y.scale(&Rational::from(proof.shear), b)?, b)?;
    for (key, p) in request.variables.iter().zip([x, y]) {
        symbols.insert(key, arena.import(&p.to_expr(name, b)?, b)?);
    }
    let g = project::poly(&proof.eliminant, b)?.to_expr(name, b)?;
    let f = arena.import(&g, b)?;
    let zero = arena.number("0", b)?;
    Ok(arena.call(op::EQ, &[f, zero], b)?)
}

pub(super) fn describe(
    labels: &[String],
    t: &str,
    s: i64,
    definitions: Vec<String>,
    b: &mut Budget,
) -> Result<SectionSpace> {
    let [x, y] = labels else {
        return Err(Error::Invariant("expected two plane coordinates"));
    };
    b.reserve(x.len() + y.len() + t.len() + 32)?;
    let projection = match s {
        0 => format!("{t}={x}"),
        1 => format!("{t}={x}+{y}"),
        -1 => format!("{t}={x}-{y}"),
        _ => format!("{t}={x}{s:+}{y}"),
    };
    Ok(SectionSpace::Plane {
        projection,
        definitions,
    })
}
