//! Present a disjoint cover without mixing the local parameter spaces.
use super::{Certificate, SectionChart, SectionResult, Task};
use crate::{Bound, Bounds, Budget, Counterexample, Error, Goal, Result, Status};
use math_cert::real::{
    Decision,
    section::{Outcome, Summary},
};
use serde::Serialize;

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
pub enum SectionConclusion {
    Single(Box<SectionChart>),
    Union(Box<SectionUnion>),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct SectionUnion {
    pub status: Status,
    pub complete: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<&'static str>,
    pub charts: Vec<SectionChart>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<SectionCounterexample>,
    #[serde(flatten, skip_serializing_if = "Option::is_none")]
    pub bounds: Option<SectionBounds>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct SectionCounterexample {
    pub chart: usize,
    #[serde(flatten)]
    pub witness: Counterexample,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SectionBounds {
    Empty,
    Nonempty {
        infimum: SectionBound,
        supremum: SectionBound,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SectionBound {
    Unbounded,
    Finite {
        value: String,
        exact: String,
        attained: bool,
        /// Every chart with this bound, even if it is only a limit there.
        charts: Box<[usize]>,
        /// The corresponding local optimizer set in each of these charts
        /// contributes all its points in original coordinates.
        attaining_charts: Box<[usize]>,
    },
}

impl SectionConclusion {
    pub fn status(&self) -> Status {
        match self {
            Self::Single(c) => c.status(),
            Self::Union(c) => c.status,
        }
    }
    pub fn single(&self) -> Result<&SectionChart> {
        match self {
            Self::Single(c) => Ok(c),
            Self::Union(_) => Err(Error::Invalid("multiple coordinates, select a chart")),
        }
    }
    pub fn charts(&self) -> &[SectionChart] {
        match self {
            Self::Single(c) => std::slice::from_ref(c.as_ref()),
            Self::Union(c) => &c.charts,
        }
    }
    pub(super) fn winners(&self, minimum: bool) -> Result<&[usize]> {
        if self.status() != Status::Certified {
            return Err(Error::Invalid("requires certified bounds"));
        }
        let Self::Union(c) = self else {
            return match &self.single()?.result {
                SectionResult::Bounds(_) => Ok(&[0]),
                _ => Err(Error::Invalid("requires bounds")),
            };
        };
        let Some(range) = &c.bounds else {
            return Err(Error::Invalid("requires bounds"));
        };
        let SectionBounds::Nonempty { infimum, supremum } = range else {
            return Ok(&[]);
        };
        match if minimum { infimum } else { supremum } {
            SectionBound::Unbounded => Ok(&[]),
            SectionBound::Finite {
                attaining_charts, ..
            } => Ok(attaining_charts),
        }
    }
}

fn bound(
    charts: &[SectionChart],
    ties: Vec<usize>,
    minimum: bool,
    b: &mut Budget,
) -> Result<SectionBound> {
    let mut repr = None;
    b.reserve(ties.len().saturating_mul(size_of::<usize>()))?;
    let mut hits = Vec::with_capacity(ties.len());
    for &i in &ties {
        b.work(1)?;
        let SectionResult::Bounds(r) = &charts[i].result else {
            return Err(Error::Invariant("missing local bound"));
        };
        let Bounds::Nonempty { infimum, supremum } = &r.result else {
            return Err(Error::Invariant("empty tied chart"));
        };
        let side = if minimum { infimum } else { supremum };
        let Bound::Finite {
            value,
            exact,
            attained,
            ..
        } = side
        else {
            return Ok(SectionBound::Unbounded);
        };
        if repr.is_none() {
            b.reserve(value.len() + exact.len())?;
            repr = Some((value.clone(), exact.clone()));
        }
        if *attained {
            hits.push(i);
        }
    }
    let (value, exact) = repr.ok_or(Error::Invariant("missing bound"))?;
    Ok(SectionBound::Finite {
        value,
        exact,
        attained: !hits.is_empty(),
        charts: ties.into_boxed_slice(),
        attaining_charts: hits.into_boxed_slice(),
    })
}

fn counterexample_at(
    charts: &[SectionChart],
    chart: usize,
    b: &mut Budget,
) -> Result<SectionCounterexample> {
    let SectionResult::Real(r) = &charts[chart].result else {
        return Err(Error::Invariant("wrong counterexample type"));
    };
    let example = r
        .counterexample
        .as_ref()
        .ok_or(Error::Invariant("missing counterexample"))?;
    b.reserve(example.point.len())?;
    Ok(SectionCounterexample {
        chart,
        witness: example.clone(),
    })
}

fn inconsistent(task: Task, empty: bool) -> (Status, Option<&'static str>) {
    if !empty {
        return (Status::Unknown, Some("inconsistent_assumptions"));
    }
    let status = match task {
        Task::Real {
            goal: Goal::Sign | Goal::Solve,
        }
        | Task::Bounds => Status::Certified,
        _ => Status::Unknown,
    };
    (status, Some("inconsistent_system"))
}

pub(super) fn conclude(
    c: &Certificate,
    mut charts: Vec<SectionChart>,
    summary: Summary,
    b: &mut Budget,
) -> Result<SectionConclusion> {
    if charts.len() == 1 {
        return Ok(SectionConclusion::Single(Box::new(
            charts.pop().ok_or(Error::Invariant("no chart"))?,
        )));
    }
    let empty = !charts.iter().any(|c| c.checked.domain.iter().any(|v| *v));
    let mut counterexample = None;
    let mut bounds = None;
    let mut status = Status::Certified;
    let mut reason = None;
    match summary {
        Summary::Real { decision, chart } => match decision {
            Decision::Counterexample { .. } => {
                counterexample = Some(counterexample_at(&charts, chart, b)?);
                status = Status::Disproved;
            }
            Decision::NoCommonDomain => {
                status = Status::Unknown;
                reason = Some("no_common_domain");
            }
            Decision::InconsistentAssumptions => {
                (status, reason) = inconsistent(c.request.task, empty);
            }
            Decision::EmptyDerivativeDomain => {
                return Err(Error::Invariant("derivative on a section"));
            }
            Decision::Established => {}
        },
        Summary::Bounds { infimum, supremum } => {
            bounds = Some(if infimum.is_empty() {
                let admitted = charts.iter().any(|v| match v.outcome() {
                    Outcome::Bounds(r) => r.cells.iter().any(|x| x.admitted),
                    _ => false,
                });
                if !admitted {
                    (status, reason) = inconsistent(Task::Bounds, empty);
                }
                SectionBounds::Empty
            } else {
                SectionBounds::Nonempty {
                    infimum: bound(&charts, infimum, true, b)?,
                    supremum: bound(&charts, supremum, false, b)?,
                }
            })
        }
    }
    Ok(SectionConclusion::Union(Box::new(SectionUnion {
        status,
        complete: true,
        reason,
        charts,
        counterexample,
        bounds,
    })))
}
