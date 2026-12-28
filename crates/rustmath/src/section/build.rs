//! Construct one local parametrization. The original system and every
//! additional exclusion enter the projected question before search.
use super::{
    cover::Start,
    graph::{EQUALITIES, equation},
    pivot,
};
use crate::{Budget, Error, Expr, Result, bind::coefficients};
use math_algebra::{GraphProduct, LinearFactor, Poly, reduce, split_samples};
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
    pub source: usize,
    pub reverse: bool,
}

pub(super) enum ProbeKind {
    Linear(Vec<Id>),
    Product { pick: Pick, exclude: Vec<Id> },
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
    pub block: Option<super::block::Reduction>,
}

fn encode(g: &GraphProduct, b: &mut Budget) -> Result<Split> {
    let coefficient = Coordinate {
        numerator: coefficients(g.coefficient.numerator().coefficients(), b)?,
        denominator: coefficients(g.coefficient.denominator().coefficients(), b)?,
    };
    let mut list = |factors: &[LinearFactor]| -> Result<Vec<Factor>> {
        b.reserve(factors.len().saturating_mul(size_of::<Factor>()))?;
        factors
            .iter()
            .map(|f| {
                Ok(Factor {
                    numerator: coefficients(f.numerator.coefficients(), b)?,
                    denominator: coefficients(f.denominator.coefficients(), b)?,
                    multiplicity: f.multiplicity,
                })
            })
            .collect::<Result<_>>()
    };
    Ok(Split {
        coefficient,
        factors: list(&g.factors)?,
        reverse: list(&g.reverse)?,
    })
}

pub(super) struct BuilderState<'a, 'b> {
    pub expr: &'a Expr,
    pub request: &'a Request,
    pub parameter: usize,
    pub arena: &'b mut Builder,
    pub symbols: &'b mut BTreeMap<&'a str, Id>,
    pub turns: Vec<Id>,
}

impl<'a> BuilderState<'a, '_> {
    /// Sample the original residual on a grid large enough for its
    /// syntactic degree. Replay will instead use coefficient arithmetic.
    pub(super) fn ordinate_samples(
        &mut self,
        row: usize,
        name: &'a str,
        b: &mut Budget,
    ) -> Result<Vec<math_algebra::Fraction>> {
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
        Ok(samples)
    }

    fn product(&mut self, row: usize, name: &'a str, b: &mut Budget) -> Result<Pick> {
        let samples = self.ordinate_samples(row, name, b)?;
        let product = split_samples(&samples, b)?.ok_or(Error::Unsupported(
            "the equation does not split into rational graphs on this axis",
        ))?;
        b.reserve(size_of::<GraphProduct>() + 32)?;
        Ok(Pick {
            product: Arc::new(product),
            index: 0,
            source: self.parameter,
            reverse: false,
        })
    }

    fn at(&mut self, p: &Poly, t: Id, b: &mut Budget) -> Result<Id> {
        let name = self.request.variables[self.parameter].as_str();
        let value = p.to_expr(name, b)?;
        self.arena
            .import_with(&value, &BTreeMap::from([(name, t)]), b)
            .map_err(Into::into)
    }

    fn quotient(&mut self, r: &LinearFactor, t: Id, b: &mut Budget) -> Result<Id> {
        let u = self.at(&r.numerator, t, b)?;
        let v = self.at(&r.denominator, t, b)?;
        Ok(self.arena.call(op::DIV, &[u, v], b)?)
    }

    /// Test the polynomial factor, including at a pole of that graph.
    fn previous(&mut self, r: &LinearFactor, t: Id, y: Id, b: &mut Budget) -> Result<Id> {
        let v = self.at(&r.denominator, t, b)?;
        let u = self.at(&r.numerator, t, b)?;
        let left = self.arena.call(op::MUL, &[v, y], b)?;
        Ok(self.arena.call(op::SUB, &[left, u], b)?)
    }

    fn choose_root(&mut self, pick: &Pick, b: &mut Budget) -> Result<(Id, Vec<Id>)> {
        let g = &pick.product;
        let t = *self
            .symbols
            .get(self.request.variables[pick.source].as_str())
            .ok_or(EQUALITIES)?;
        let limit = g.factors.len() + g.reverse.len() + 3;
        b.reserve(limit.saturating_mul(size_of::<Id>()))?;
        let mut exclude = Vec::with_capacity(limit);
        for p in [g.coefficient.numerator(), g.coefficient.denominator()] {
            if !p.is_constant() || p.is_zero() {
                exclude.push(self.at(p, t, b)?);
            }
        }
        let (y, prior) = if pick.reverse {
            let y = self
                .turns
                .pop()
                .ok_or(Error::Invariant("no reverse coordinate"))?;
            exclude.push(self.at(&g.reverse[pick.index].denominator, y, b)?);
            for f in &g.reverse[..pick.index] {
                exclude.push(self.previous(f, y, t, b)?);
            }
            (y, &g.factors[..])
        } else if g.factors.is_empty() {
            let zero = self.arena.number("0", b)?;
            exclude.push(zero);
            return Ok((zero, exclude));
        } else {
            let f = g
                .factors
                .get(pick.index)
                .ok_or(Error::Invariant("no such factor"))?;
            (self.quotient(f, t, b)?, &g.factors[..pick.index])
        };
        for f in prior {
            exclude.push(self.previous(f, t, y, b)?);
        }
        Ok((y, exclude))
    }

    pub(super) fn guard(
        &mut self,
        exclude: &[Id],
        trail: &mut Trail,
        b: &mut Budget,
    ) -> Result<()> {
        b.reserve(exclude.len().saturating_mul(2 * size_of::<Id>()))?;
        let zero = self.arena.number("0", b)?;
        for &id in exclude {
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
        let mut key = self.parameter;
        let mut t = self.symbols.remove(name.as_str()).ok_or(EQUALITIES)?;
        for pick in start.prefix.iter().rev() {
            b.work(1)?;
            if pick.reverse {
                b.reserve(2 * size_of::<Id>())?;
                self.turns.push(t);
                key = pick.source;
                t = self.quotient(&pick.product.reverse[pick.index], t, b)?;
            }
        }
        self.symbols.insert(&self.request.variables[key], t);
        for (col, q) in &start.fixed {
            let v = Poly::constant(q.clone()).to_expr(name, b)?;
            self.symbols
                .insert(&self.request.variables[*col], self.arena.import(&v, b)?);
        }
        Ok(())
    }

    /// An empty regular continuation has no more products to factor.
    /// Use placeholders only to import the original rows.
    fn close(&mut self, b: &mut Budget) -> Result<()> {
        let names = &self.request.variables;
        let zero = self.arena.number("0", b)?;
        b.work(names.len() as u64)?;
        for name in names {
            self.symbols.entry(name.as_str()).or_insert(zero);
        }
        Ok(())
    }

    fn assignment(
        &mut self,
        row: usize,
        target: Side,
        indices: &BTreeMap<&str, usize>,
        b: &mut Budget,
    ) -> Result<(usize, Id)> {
        let (l, r) = equation(self.expr, row, target)?;
        let key = self.expr.term(l)?.as_user().ok_or(EQUALITIES)?;
        let column = *indices.get(key).ok_or(EQUALITIES)?;
        let rhs = self.arena.import_with(&self.expr.at(r)?, self.symbols, b)?;
        Ok((column, rhs))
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
                Binding::Explicit { row, target } => self.assignment(*row, *target, &indices, b)?,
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
            if trail.splits.last().is_some_and(|s| s.factors.is_empty()) {
                self.close(b)?;
                break;
            }
        }
        if !self.turns.is_empty() || prefix.next().is_some() {
            return Err(Error::Invariant("unconsumed graph choices"));
        }
        if self.symbols.len() < names.len() {
            self.block(bindings.len(), &mut trail, b)?;
        }
        Ok((self.arena.import_with(self.expr, self.symbols, b)?, trail))
    }
}
