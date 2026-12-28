//! Enumerate siblings and freeze the prefix at each rational free fiber.
use super::{
    build::{Pick, Probe, ProbeKind},
    graph,
    project::Prepared,
};
use crate::{Budget, Error, Expr, Rational, Result, present::coefficient};
use math_algebra::{Fraction, reduce};
use math_cert::{
    linear::Request,
    real::{
        Point, Term, Witness,
        section::{Binding, Block, Choice, Projection, Side, Split},
    },
};
use std::collections::{BTreeMap, VecDeque};

pub(super) struct Start {
    pub parent: usize,
    pub binding: usize,
    pub coordinate: usize,
    pub choice: Choice,
    pub prefix: Vec<Pick>,
    pub fixed: Vec<(usize, Rational)>,
}

pub(super) struct Search {
    /// Each row becomes a restriction as soon as its last variable is bound.
    ready: Vec<usize>,
    pub pending: VecDeque<Start>,
}

fn rational_points<'a>(
    witness: &'a Witness,
    b: &mut Budget,
) -> Result<Vec<(&'a String, Rational)>> {
    let candidates = witness.points.iter().filter_map(|p| match p {
        Point::Rational { value } => Some(value),
        Point::Isolated { .. } => None,
    });
    b.work(witness.points.len() as u64)?;
    b.reserve(witness.points.len().saturating_mul(96))?;
    candidates
        .map(|text| Ok((text, coefficient(text, b)?)))
        .collect()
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
                Binding::Linear { column, .. } | Binding::Polynomial { column, .. } => {
                    request.variables[*column].as_str()
                }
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
                // A terminal block binds the remaining names simultaneously.
                Term::Variable { name } => order
                    .get(name.as_str())
                    .copied()
                    .unwrap_or(bindings.len() + 1),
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

    fn siblings(
        &mut self,
        chart: usize,
        parent: Option<&Start>,
        plan: &Prepared,
        probe: &Probe,
        prefix: &[Pick],
        b: &mut Budget,
    ) -> Result<()> {
        let k = prefix.len() - 1;
        let old = parent.map_or(&[][..], |s| s.fixed.as_slice());
        let g = &prefix[k].product;
        let choices = (1..g.factors.len())
            .map(|i| (false, i))
            .chain((0..g.reverse.len()).map(|i| (true, i)));
        for (reverse, index) in choices {
            b.work((old.len() + prefix.len()) as u64)?;
            b.reserve(
                prefix.len().saturating_mul(size_of::<Pick>())
                    + old.len().saturating_mul(192)
                    + 2 * size_of::<Start>(),
            )?;
            let mut path = prefix.to_vec();
            path[k].index = index;
            path[k].reverse = reverse;
            self.pending.push_back(Start {
                parent: chart,
                binding: probe.binding,
                coordinate: if reverse {
                    probe.column
                } else {
                    plan.coordinate
                        .ok_or(Error::Invariant("no variable for chart continuation"))?
                },
                choice: if reverse {
                    Choice::Reverse { index }
                } else {
                    Choice::Factor { index }
                },
                fixed: old.to_vec(),
                prefix: path,
            });
        }
        Ok(())
    }

    fn fiber(
        &mut self,
        chart: usize,
        plan: &Prepared,
        (binding, column): (usize, usize),
        text: &str,
        q: &Rational,
        b: &mut Budget,
    ) -> Result<()> {
        let system = plan.system.as_ref().ok_or(graph::EQUALITIES)?;
        b.reserve((binding + 1).saturating_mul(192) + text.len() + 2 * size_of::<Start>())?;
        let mut fixed = Vec::with_capacity(binding + 1);
        for &(col, id) in &plan.trail.columns[..=binding] {
            let v = reduce(&system.at(id)?, &plan.variable, b)?
                .value(q, b)?
                .ok_or(Error::Invariant(
                    "undefined prefix at an exceptional parameter",
                ))?;
            fixed.push((col, v));
        }
        self.pending.push_back(Start {
            parent: chart,
            binding,
            coordinate: column,
            choice: Choice::Fiber {
                value: text.to_owned(),
            },
            fixed,
            prefix: vec![],
        });
        Ok(())
    }

    pub fn extend(
        &mut self,
        chart: usize,
        start: Option<&Start>,
        plan: &mut Prepared,
        witness: &Witness,
        b: &mut Budget,
    ) -> Result<()> {
        let system = plan.system.as_ref().ok_or(graph::EQUALITIES)?;
        let name = plan.variable.as_str();
        let mut roots = rational_points(witness, b)?;
        let resume = start.map_or(0, |s| s.binding + 1);
        let mut seen = 0;
        let mut prefix = Vec::new();
        for p in &plan.trail.probes {
            if let ProbeKind::Product { pick, .. } = &p.kind {
                b.reserve(2 * size_of::<Pick>())?;
                prefix.push(pick.clone());
                if p.binding >= resume {
                    self.siblings(chart, start, plan, p, &prefix, b)?;
                }
            }
            if roots.is_empty() {
                continue;
            }
            self.restrict(&mut roots, system, name, seen..=p.binding, b)?;
            seen = p.binding + 1;
            let tests = p.components(system, name, b)?;
            retain(
                &mut roots,
                |(text, q), b| {
                    if p.binding >= resume && p.free(&tests, q, b)? {
                        self.fiber(chart, plan, (p.binding, p.column), text, q, b)?;
                        return Ok(false);
                    }
                    if matches!(&p.kind, ProbeKind::Product { .. }) {
                        for f in &tests {
                            if f.value(q, b)?.is_none_or(|v| v.is_zero()) {
                                return Ok(false);
                            }
                        }
                    }
                    Ok(true)
                },
                b,
            )?;
        }
        if let Some(mut block) = plan.trail.block.take() {
            let i = block.binding;
            if i >= resume && !roots.is_empty() {
                self.restrict(&mut roots, system, name, seen..=i, b)?;
                b.reserve(roots.len().saturating_mul(2 * size_of::<usize>()))?;
                for (text, q) in roots {
                    if let Some(column) = block.free(&q, b)? {
                        self.fiber(chart, plan, (i, column), text, &q, b)?;
                        block.evidence.free.push(column);
                    }
                }
            }
            plan.trail.block = Some(block);
        }
        Ok(())
    }
}

impl Probe {
    fn components(&self, system: &Expr, name: &str, b: &mut Budget) -> Result<Vec<Fraction>> {
        let tests = match &self.kind {
            ProbeKind::Linear(tests) => tests,
            ProbeKind::Product { exclude, .. } => exclude,
        };
        b.reserve(tests.len().saturating_mul(size_of::<Fraction>()))?;
        tests
            .iter()
            .map(|&id| Ok(reduce(&system.at(id)?, name, b)?))
            .collect()
    }
    fn free(&self, tests: &[Fraction], q: &Rational, b: &mut Budget) -> Result<bool> {
        if let ProbeKind::Product { pick, .. } = &self.kind {
            return Ok(pick
                .product
                .coefficient
                .value(q, b)?
                .is_some_and(|v| v.is_zero()));
        }
        for f in tests {
            if !f.value(q, b)?.is_some_and(|v| v.is_zero()) {
                return Ok(false);
            }
        }
        Ok(true)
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

pub(super) struct Evidence {
    projection: Projection,
    witness: Witness,
    claim: super::Claim,
    branches: Vec<math_cert::real::section::Branch>,
    splits: Vec<Split>,
    block: Option<Block>,
}
impl Evidence {
    pub fn bind(self, request: super::Request) -> super::Certificate {
        super::Certificate {
            version: math_cert::real::VERSION,
            request,
            projection: self.projection,
            witness: self.witness,
            claim: self.claim,
            branches: self.branches,
            splits: self.splits,
            block: self.block,
        }
    }
}

impl Proposal<'_> {
    pub fn single(
        &self,
        request: super::Request,
        projection: Projection,
        b: &mut Budget,
    ) -> Result<(super::Certificate, super::Report)> {
        let proof = self.evidence(&request, projection, false, b)?.bind(request);
        let report = super::replay(&proof.request, &proof, b)?;
        Ok((proof, report))
    }

    pub fn evidence(
        &self,
        request: &super::Request,
        projection: Projection,
        multi: bool,
        b: &mut Budget,
    ) -> Result<Evidence> {
        let mut root = super::project::substitute(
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
            search.extend(0, None, &mut root, &witness, b)?;
            while let Some(seed) = search.pending.pop_front() {
                let mut plan = super::project::substitute(
                    self.source,
                    &request.system,
                    self.equation,
                    &projection,
                    self.inputs,
                    Some(&seed),
                    b,
                )?;
                let (evidence, result) = plan.evidence(request.task, b)?;
                search.extend(branches.len() + 1, Some(&seed), &mut plan, &evidence, b)?;
                b.reserve(2 * size_of::<math_cert::real::section::Branch>())?;
                branches.push(math_cert::real::section::Branch {
                    parent: seed.parent,
                    binding: seed.binding,
                    choice: seed.choice,
                    splits: plan.trail.splits,
                    block: plan.trail.block.map(|p| p.evidence),
                    witness: evidence,
                    claim: result,
                });
            }
        }
        Ok(Evidence {
            splits: root.trail.splits,
            block: root.trail.block.map(|p| p.evidence),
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
