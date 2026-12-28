//! Search for exceptional fibers on a checked cut grid. Test each row
//! at zero and one independently of structural coefficient recovery.
use super::{graph, project::Prepared};
use crate::{Budget, Error, Expr, Rational, Result, present::coefficient};
use math_algebra::reduce;
use math_cert::{
    linear::Request,
    real::{
        Point, Term, Witness,
        section::{Binding, Projection, Side},
    },
};
use math_kernel::Id;
use std::collections::{BTreeMap, VecDeque};

pub(super) struct Probe {
    pub binding: usize,
    pub column: usize,
    pub tests: Vec<Id>,
}

pub(super) struct Start {
    pub parent: usize,
    pub binding: usize,
    pub coordinate: usize,
    pub value: String,
    pub fixed: Vec<(usize, Rational)>,
}

pub(super) struct Search {
    /// Each row becomes a restriction as soon as its last variable is bound.
    ready: Vec<usize>,
    pub pending: VecDeque<Start>,
}

impl Search {
    pub fn new(
        request: &Request,
        equation: &Expr,
        projection: &Projection,
        b: &mut Budget,
    ) -> Result<Self> {
        let Projection::Graph {
            coordinate,
            bindings,
        } = projection
        else {
            return Err(Error::Invariant("no graph for exceptional fibers"));
        };
        b.reserve(request.variables.len().saturating_mul(96))?;
        let mut order = BTreeMap::from([(request.variables[*coordinate].as_str(), 0usize)]);
        for (i, binding) in bindings.iter().enumerate() {
            b.work(1)?;
            let name = match binding {
                Binding::Linear { column, .. } => request.variables[*column].as_str(),
                Binding::Explicit { row, target } => {
                    let (key, _) = graph::equation(equation, *row, *target)?;
                    equation.term(key)?.as_user().ok_or(graph::EQUALITIES)?
                }
            };
            order.insert(name, i + 1);
        }
        let terms = &request.input.terms;
        b.reserve(terms.len().saturating_mul(2 * size_of::<usize>()))?;
        let mut stages = Vec::<usize>::with_capacity(terms.len());
        for t in terms {
            b.work(1)?;
            let stage = match t {
                Term::Variable { name } => *order.get(name.as_str()).ok_or(graph::EQUALITIES)?,
                Term::Apply { args, .. } => {
                    b.work(args.len() as u64)?;
                    args.iter().map(|j| stages[*j as usize]).max().unwrap_or(0)
                }
                _ => 0,
            };
            stages.push(stage);
        }
        let ready = graph::rows(terms)?.map(|i| stages[i]).collect();
        Ok(Self {
            ready,
            pending: VecDeque::new(),
        })
    }

    fn restrict(
        &self,
        roots: &mut Vec<(&String, Rational)>,
        system: &Expr,
        name: &str,
        range: std::ops::RangeInclusive<usize>,
        b: &mut Budget,
    ) -> Result<()> {
        // Remove any point outside the source domain of earlier rows.
        b.work(self.ready.len() as u64)?;
        for (row, &stage) in self.ready.iter().enumerate() {
            if !range.contains(&stage) {
                continue;
            }
            let (l, r) = graph::equation(system, row, Side::Left)?;
            let a = reduce(&system.at(l)?, name, b)?;
            let d = reduce(&system.at(r)?, name, b)?;
            retain(
                roots,
                |(_, q), b| {
                    let left = a.value(q, b)?;
                    Ok(left.is_some() && left == d.value(q, b)?)
                },
                b,
            )?;
        }
        Ok(())
    }

    pub fn extend(
        &mut self,
        chart: usize,
        start: Option<&Start>,
        plan: &Prepared,
        witness: &Witness,
        b: &mut Budget,
    ) -> Result<()> {
        let Some(system) = &plan.system else {
            return Err(graph::EQUALITIES);
        };
        let name = plan.variable.as_str();
        let candidates = witness.points.iter().filter_map(|p| match p {
            Point::Rational { value } => Some(value),
            Point::Isolated { .. } => None,
        });
        b.work(witness.points.len() as u64)?;
        b.reserve(witness.points.len().saturating_mul(96))?;
        let mut roots = candidates
            .map(|text| Ok((text, coefficient(text, b)?)))
            .collect::<Result<Vec<_>>>()?;
        let mut seen = start.map_or(0, |s| s.binding + 1);
        for p in &plan.probes {
            if p.binding < seen || roots.is_empty() {
                continue;
            }

            b.reserve(
                p.tests
                    .len()
                    .saturating_mul(size_of::<math_algebra::Fraction>()),
            )?;
            let mut tests = Vec::with_capacity(p.tests.len());
            for &id in &p.tests {
                tests.push(reduce(&system.at(id)?, name, b)?);
            }
            self.restrict(&mut roots, system, name, seen..=p.binding, b)?;
            seen = p.binding + 1;
            retain(
                &mut roots,
                |(text, q), b| {
                    for t in &tests {
                        if !t.value(q, b)?.is_some_and(|v| v.is_zero()) {
                            return Ok(true);
                        }
                    }
                    let previous = start.map_or(&[][..], |s| s.fixed.as_slice());
                    b.reserve(
                        (previous.len() + 1)
                            .saturating_mul(192)
                            .saturating_add(text.len()),
                    )?;
                    b.work(previous.len() as u64)?;
                    let mut fixed = Vec::with_capacity(previous.len() + 1);
                    fixed.extend_from_slice(previous);
                    fixed.push((plan.coordinate, q.clone()));
                    self.pending.push_back(Start {
                        parent: chart,
                        binding: p.binding,
                        coordinate: p.column,
                        value: (*text).clone(),
                        fixed,
                    });
                    Ok(false)
                },
                b,
            )?;
        }
        Ok(())
    }
}

fn retain<T>(
    items: &mut Vec<T>,
    mut test: impl FnMut(&T, &mut Budget) -> Result<bool>,
    b: &mut Budget,
) -> Result<()> {
    let mut next = 0;
    for i in 0..items.len() {
        b.work(1)?;
        if test(&items[i], b)? {
            items.swap(i, next);
            next += 1;
        }
    }
    items.truncate(next);
    Ok(())
}

pub(super) struct Proposal<'a> {
    pub source: &'a crate::Session,
    pub equation: &'a Expr,
    pub inputs: &'a [Expr],
}

impl Proposal<'_> {
    pub fn evidence(
        &self,
        request: super::Request,
        projection: Projection,
        multi: bool,
        b: &mut Budget,
    ) -> Result<super::Certificate> {
        let root = super::project::substitute(
            self.source,
            &request.system,
            self.equation,
            &projection,
            self.inputs,
            None,
            b,
        )?;
        let (witness, claim) = root.evidence(request.task, b)?;
        let mut branches = Vec::new();
        if multi {
            let mut search = Search::new(&request.system, self.equation, &projection, b)?;
            search.extend(0, None, &root, &witness, b)?;
            while let Some(seed) = search.pending.pop_front() {
                let plan = super::project::substitute(
                    self.source,
                    &request.system,
                    self.equation,
                    &projection,
                    self.inputs,
                    Some(&seed),
                    b,
                )?;
                let (evidence, result) = plan.evidence(request.task, b)?;
                search.extend(branches.len() + 1, Some(&seed), &plan, &evidence, b)?;
                b.reserve(2 * size_of::<math_cert::real::section::Branch>())?;
                branches.push(math_cert::real::section::Branch {
                    parent: seed.parent,
                    binding: seed.binding,
                    value: seed.value,
                    witness: evidence,
                    claim: result,
                });
            }
        }
        Ok(super::Certificate {
            version: math_cert::real::VERSION,
            request,
            projection,
            witness,
            claim,
            branches,
        })
    }
}

impl Prepared {
    fn evidence(&self, task: super::Task, b: &mut Budget) -> Result<(Witness, super::Claim)> {
        match task {
            super::Task::Bounds => {
                let table = self.projected.variation_table(&self.terms[0], b)?;
                let range = crate::bounds::propose(&self.terms[0], &table, b)?;
                Ok((table.witness, super::Claim::Bounds { range }))
            }
            super::Task::Real { goal } => {
                let c = self.projected.real_evidence(goal, &self.terms, b)?;
                Ok((
                    c.witness,
                    super::Claim::Real {
                        decision: c.report.decision,
                    },
                ))
            }
        }
    }
}
