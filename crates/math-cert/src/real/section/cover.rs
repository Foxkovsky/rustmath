//! The parent generates every required continuation before the checker
//! reads the child witnesses. Branch identifiers follow this exact order.
use super::{
    CertError, Certificate, Chart, Claim, Decision, Line, Meter, Projection, Q, Report, Result,
    Summary, Task, affine, bounds, check_goal, graph,
};
use crate::real::image::Selected;
use std::collections::VecDeque;

fn continuation<'a>(
    c: &'a Certificate,
    index: usize,
    pending: &mut VecDeque<(usize, graph::Start<'a>)>,
) -> Result<(Option<graph::Start<'a>>, graph::Evidence<'a>)> {
    let (start, splits, block) = if index == 0 {
        (None, &c.splits, c.block.as_ref())
    } else {
        let turn = &c.branches[index - 1];
        let (parent, seed) = pending
            .pop_front()
            .ok_or(CertError::IncompleteCasePartition)?;
        if turn.parent != parent || turn.binding != seed.binding || turn.choice != seed.choice {
            return Err(CertError::IncompleteCasePartition);
        }
        (Some(seed), &turn.splits, turn.block.as_ref())
    };
    Ok((start, graph::Evidence { splits, block }))
}

pub(super) fn verify(c: &Certificate, m: &mut Meter<'_>) -> Result<Report> {
    let n = c.branches.len().saturating_add(1);
    m.pay(n, n.saturating_mul(size_of::<Chart>()))?;
    let mut charts = Vec::with_capacity(n);
    let system = &c.request.system;
    let mut pending = VecDeque::<(usize, graph::Start<'_>)>::new();
    for index in 0..n {
        let (start, evidence) = continuation(c, index, &mut pending)?;
        let (witness, claim) = c.chart(index).ok_or(CertError::InvalidTargetArity)?;
        let line = Line::check(witness, m)?;
        let (coordinate, axis, graph) = match &c.projection {
            Projection::Affine { space, rank } => {
                if !evidence.splits.is_empty() || evidence.block.is_some() {
                    return Err(CertError::RouteMismatch);
                }
                let (j, axis) = affine(system, space, rank, m)?;
                (Some(j), axis, None)
            }
            Projection::Graph {
                coordinate,
                bindings,
            } => {
                let j = start.as_ref().map_or(*coordinate, |s| s.coordinate);
                let projection = graph::check(system, j, bindings, start, evidence, &line, m)?;
                if pending.len().saturating_add(projection.children.len()) > n - index - 1 {
                    return Err(CertError::IncompleteCasePartition);
                }
                pending.extend(projection.children.into_iter().map(|seed| (index, seed)));
                (Some(j), projection.axis, Some(projection.values))
            }
            Projection::Plane { proof } => {
                if !evidence.splits.is_empty() || evidence.block.is_some() {
                    return Err(CertError::RouteMismatch);
                }
                let (axis, values) = graph::plane::check(system, proof, &line, m)?;
                (None, axis, Some(values))
            }
        };
        let domain = axis.mask(&line, m)?;
        let outcome = check_goal(&c.request, witness, claim, &axis, &line, m)?;
        charts.push(Chart {
            coordinate,
            domain,
            graph,
            outcome,
        });
    }
    if !pending.is_empty() {
        return Err(CertError::IncompleteCasePartition);
    }
    Ok(Report {
        charts,
        summary: summarize(c, m)?,
    })
}

fn summarize(c: &Certificate, m: &mut Meter<'_>) -> Result<Summary> {
    let claims = std::iter::once(&c.claim).chain(c.branches.iter().map(|p| &p.claim));
    match c.request.task {
        Task::Real { .. } => {
            let mut answer = (Decision::InconsistentAssumptions, 0);
            for (i, c) in claims.enumerate() {
                let Claim::Real { decision: d } = c else {
                    return Err(CertError::RouteMismatch);
                };
                // A disjoint union has a counterexample iff any member does.
                // A common domain exists if it exists in any nonempty chart.
                match (*d, answer.0) {
                    (Decision::Counterexample { .. }, _) => {
                        return Ok(Summary::Real {
                            decision: *d,
                            chart: i,
                        });
                    }
                    (
                        Decision::Established,
                        Decision::InconsistentAssumptions | Decision::NoCommonDomain,
                    )
                    | (Decision::NoCommonDomain, Decision::InconsistentAssumptions) => {
                        answer = (*d, i)
                    }
                    _ => {}
                }
            }
            Ok(Summary::Real {
                decision: answer.0,
                chart: answer.1,
            })
        }
        Task::Bounds => {
            let (mut lower, mut upper) = (Side::default(), Side::default());
            for (i, claim) in claims.enumerate() {
                let Claim::Bounds { range } = claim else {
                    return Err(CertError::RouteMismatch);
                };
                if let bounds::Claim::Nonempty { infimum, supremum } = range {
                    lower.include(i, infimum, -1, m)?;
                    upper.include(i, supremum, 1, m)?;
                }
            }
            Ok(Summary::Bounds {
                infimum: lower.charts,
                supremum: upper.charts,
            })
        }
    }
}

#[derive(Default)]
struct Side {
    value: Option<Selected>,
    charts: Vec<usize>,
}

impl Side {
    fn include(
        &mut self,
        i: usize,
        side: &bounds::Limit,
        direction: i8,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        m.pay(1, 2 * size_of::<usize>())?;
        let next = match side {
            bounds::Limit::Unbounded => None,
            bounds::Limit::Finite { value } => Some(Selected::check(value, m)?),
        };
        // At either end an unbounded interval beats every finite value.
        let order = match (&next, &self.value) {
            _ if self.charts.is_empty() => 1,
            (None, None) => 0,
            (None, _) => 1,
            (_, None) => -1,
            (Some(x), Some(y)) => {
                direction * x.compare(&[Q::zero(), Q::one()], &[Q::one()], 1, y, m)?
            }
        };
        if order > 0 {
            self.value = next;
            self.charts.clear();
        }
        if order >= 0 {
            self.charts.push(i);
        }
        Ok(())
    }
}
