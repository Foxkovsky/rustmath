//! Construct one local parametrization. The original system and every
//! additional exclusion enter the projected question before search.
use super::{
    cover::Start,
    graph::{EQUALITIES, equation},
    pivot,
};
use crate::{Budget, Error, Expr, Result, bind::coefficients};
use math_algebra::{GraphProduct, Poly, reduce, split_samples};
use math_cert::{
    linear::Request,
    real::section::{Binding, Coordinate, Factor, Side, Split},
};
use math_kernel::{Builder, Id, op};
use std::{collections::BTreeMap, sync::Arc};

#[derive(Clone)]
pub(super) struct Pick {
    pub product: Arc<GraphProduct>,
    pub index: usize,
}

pub(super) enum ProbeKind {
    Linear(Vec<Id>),
    Product { pick: Pick, exclude: Vec<Poly> },
}

pub(super) struct Probe {
    pub binding: usize,
    pub column: usize,
    pub kind: ProbeKind,
}

#[derive(Default)]
pub(super) struct Trail {
    pub probes: Vec<Probe>,
    pub columns: Vec<(usize, Id)>,
    pub guards: Vec<Id>,
    pub splits: Vec<Split>,
}

fn encode(g: &GraphProduct, b: &mut Budget) -> Result<Split> {
    let coefficient = Coordinate {
        numerator: coefficients(g.coefficient.numerator().coefficients(), b)?,
        denominator: coefficients(g.coefficient.denominator().coefficients(), b)?,
    };
    b.reserve(g.factors.len().saturating_mul(size_of::<Factor>()))?;
    let factors = g
        .factors
        .iter()
        .map(|f| {
            Ok(Factor {
                numerator: coefficients(f.numerator.coefficients(), b)?,
                denominator: coefficients(f.denominator.coefficients(), b)?,
                multiplicity: f.multiplicity,
            })
        })
        .collect::<Result<_>>()?;
    Ok(Split {
        coefficient,
        factors,
    })
}

pub(super) struct BuilderState<'a, 'b> {
    pub expr: &'a Expr,
    pub request: &'a Request,
    pub parameter: usize,
    pub arena: &'b mut Builder,
    pub symbols: &'b mut BTreeMap<&'a str, Id>,
}

impl<'a> BuilderState<'a, '_> {
    /// Sample the original residual on a grid large enough for its
    /// syntactic degree. Replay will instead use coefficient arithmetic.
    fn product(&mut self, row: usize, name: &'a str, b: &mut Budget) -> Result<Pick> {
        let target = &self.request.variables[self.parameter];
        let (l, r) = equation(self.expr, row, Side::Left)?;
        let d = pivot::degree(&self.request.input.terms, name, row, b)?;
        let n = d.checked_add(1).ok_or(math_kernel::Resource::Operations)?;
        let bytes = n
            .checked_mul(size_of::<math_algebra::Fraction>())
            .ok_or(math_kernel::Resource::Memory)?;
        b.work(n as u64)?;
        b.reserve(bytes)?;
        let mut samples = Vec::with_capacity(n);
        for k in 0..n {
            self.symbols
                .insert(name, self.arena.number(&k.to_string(), b)?);
            let u = self.arena.import_with(&self.expr.at(l)?, self.symbols, b)?;
            let v = self.arena.import_with(&self.expr.at(r)?, self.symbols, b)?;
            let id = self.arena.call(op::SUB, &[u, v], b)?;
            let sample = self.arena.snapshot(id, b)?;
            samples.push(reduce(&sample, target, b)?);
        }
        let product = split_samples(&samples, b)?.ok_or(Error::Unsupported(
            "the equation does not split into rational graphs on this axis",
        ))?;
        b.reserve(size_of::<GraphProduct>() + 32)?;
        Ok(Pick {
            product: Arc::new(product),
            index: 0,
        })
    }

    /// The first factor owns an intersection. A pole in an earlier
    /// denominator leaves a nonzero determinant for a valid current root.
    fn choose_root(&mut self, pick: &Pick, b: &mut Budget) -> Result<(Id, Vec<Poly>)> {
        let g = &pick.product;
        let target = &self.request.variables[self.parameter];
        b.reserve((pick.index + 3).saturating_mul(size_of::<Poly>()))?;
        let mut exclude = Vec::with_capacity(pick.index + 3);
        exclude.push(g.coefficient.numerator().clone());
        exclude.push(g.coefficient.denominator().clone());
        if g.factors.is_empty() {
            exclude.push(Poly::zero());
            return Ok((self.arena.number("0", b)?, exclude));
        }
        let f = g
            .factors
            .get(pick.index)
            .ok_or(Error::Invariant("no such factor"))?;
        for q in &g.factors[..pick.index] {
            let l = f.numerator.mul(&q.denominator, b)?;
            let r = f.denominator.mul(&q.numerator, b)?;
            exclude.push(l.sub(&r, b)?);
        }
        let u = self.arena.import(&f.numerator.to_expr(target, b)?, b)?;
        let v = self.arena.import(&f.denominator.to_expr(target, b)?, b)?;
        let id = self.arena.call(op::DIV, &[u, v], b)?;
        Ok((id, exclude))
    }

    fn guard(&mut self, exclude: &[Poly], trail: &mut Trail, b: &mut Budget) -> Result<()> {
        let target = &self.request.variables[self.parameter];
        b.reserve(exclude.len().saturating_mul(2 * size_of::<Id>()))?;
        let zero = self.arena.number("0", b)?;
        for p in exclude {
            b.work(1)?;
            if p.is_constant() && !p.is_zero() {
                continue;
            }
            let id = self.arena.import(&p.to_expr(target, b)?, b)?;
            trail.guards.push(self.arena.call(op::NE, &[id, zero], b)?);
        }
        Ok(())
    }

    fn factor(
        &mut self,
        binding: usize,
        column: usize,
        row: usize,
        prior: Option<&Pick>,
        trail: &mut Trail,
        b: &mut Budget,
    ) -> Result<Id> {
        let pick = if let Some(p) = prior {
            p.clone()
        } else {
            let p = self.product(row, &self.request.variables[column], b)?;
            b.reserve(2 * size_of::<Split>())?;
            trail.splits.push(encode(&p.product, b)?);
            p
        };
        let (id, exclude) = self.choose_root(&pick, b)?;
        self.guard(&exclude, trail, b)?;
        trail.probes.push(Probe {
            binding,
            column,
            kind: ProbeKind::Product { pick, exclude },
        });
        Ok(id)
    }

    fn restore(&mut self, start: Option<&Start>, b: &mut Budget) -> Result<()> {
        let Some(start) = start else { return Ok(()) };
        let name = &self.request.variables[self.parameter];
        for (col, q) in &start.fixed {
            let v = Poly::constant(q.clone()).to_expr(name, b)?;
            self.symbols
                .insert(&self.request.variables[*col], self.arena.import(&v, b)?);
        }
        Ok(())
    }

    pub fn instantiate(
        &mut self,
        bindings: &[Binding],
        start: Option<&Start>,
        b: &mut Budget,
    ) -> Result<(Id, Trail)> {
        self.restore(start, b)?;
        let names = &self.request.variables;
        b.reserve(names.len().saturating_mul(192 + size_of::<Probe>()))?;
        let indices: BTreeMap<_, _> = names
            .iter()
            .enumerate()
            .map(|(i, k)| (k.as_str(), i))
            .collect();
        let mut trail = Trail::default();
        for (&name, &id) in self.symbols.iter() {
            let column = *indices.get(name).ok_or(EQUALITIES)?;
            trail.columns.push((column, id));
        }
        let mut prefix = start.map_or(&[][..], |s| s.prefix.as_slice()).iter();
        let first = trail.columns.len() - 1;
        for (binding, kind) in bindings.iter().enumerate().skip(first) {
            b.work(1)?;
            let (column, id) = match kind {
                Binding::Explicit { row, target } => {
                    let (l, r) = equation(self.expr, *row, *target)?;
                    let key = self.expr.term(l)?.as_user().ok_or(EQUALITIES)?;
                    let column = *indices.get(key).ok_or(EQUALITIES)?;
                    (
                        column,
                        self.arena.import_with(&self.expr.at(r)?, self.symbols, b)?,
                    )
                }
                Binding::Linear { column, rows } => {
                    let (id, tests) = pivot::eliminate(
                        self.expr,
                        &names[*column],
                        rows,
                        self.arena,
                        self.symbols,
                        b,
                    )?;
                    trail.probes.push(Probe {
                        binding,
                        column: *column,
                        kind: ProbeKind::Linear(tests),
                    });
                    (*column, id)
                }
                Binding::Polynomial { column, row } => {
                    let id = self.factor(binding, *column, *row, prefix.next(), &mut trail, b)?;
                    (*column, id)
                }
            };
            self.symbols.insert(&names[column], id);
            trail.columns.push((column, id));
        }
        Ok((self.arena.import_with(self.expr, self.symbols, b)?, trail))
    }
}
