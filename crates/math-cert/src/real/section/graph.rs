//! Independent replay of an ordered set of rational definitions. Every
//! binding names a row or a group of rows. All equations still constrain
//! the domain, including rows which become identities with holes.

mod block;
mod form;
mod pivot;
pub(super) mod plane;
mod product;
mod start;
pub(super) use start::Start;

use super::super::{
    Op, Program, State, Term,
    expression::{self, Value},
};
use super::{
    Axis, Binding, CertError, Coordinate, Line, Meter, Q, Result, Scalar, Side, SignDomain,
    analysis, linear,
};
use std::collections::BTreeMap;

fn equations(program: &Program, m: &mut Meter<'_>) -> Result<Vec<[usize; 2]>> {
    // Check reachability, size, depth and all references before indexing.
    program.evaluate(m, |_, _, _| Ok(()))?;
    let row = |term: &Term| -> Result<_> {
        if let Term::Apply {
            op: Op::Equal,
            args,
        } = term
            && let [l, r] = args.as_slice()
        {
            return Ok([*l as usize, *r as usize]);
        }
        Err(CertError::ProblemConclusionMismatch)
    };
    let root = program.terms.last().ok_or(CertError::InvalidTargetArity)?;
    if let Term::Apply {
        op: Op::System,
        args,
    } = root
    {
        m.pay(
            args.len(),
            args.len().saturating_mul(size_of::<[usize; 2]>()),
        )?;
        if args.is_empty() {
            return Err(CertError::InvalidTargetArity);
        }
        return args
            .iter()
            .map(|idx| row(&program.terms[*idx as usize]))
            .collect();
    }
    Ok(vec![row(root)?])
}

struct Evaluator<'a> {
    terms: &'a [Term],
    cache: Vec<Option<Value>>,
    line: &'a Line,
}

impl<'a> Evaluator<'a> {
    fn new(terms: &'a [Term], line: &'a Line, m: &mut Meter<'_>) -> Result<Self> {
        m.pay(
            terms.len(),
            terms.len().saturating_mul(size_of::<Option<Value>>()),
        )?;
        Ok(Self {
            terms,
            cache: std::iter::repeat_with(|| None).take(terms.len()).collect(),
            line,
        })
    }

    /// Only original equalities in already established coordinates may
    /// prune the domain before elimination. Neither extra assumptions nor
    /// a term involving the next unknown can conceal an exceptional fiber.
    fn known_domain(&mut self, axis: &Axis<'_>, m: &mut Meter<'_>) -> Result<Vec<bool>> {
        let mut valid = axis.mask(self.line, m)?;
        let Some(Term::Apply {
            op: Op::System,
            args: rows,
        }) = self.terms.last()
        else {
            return Ok(valid);
        };
        let Axis::Graph { values, .. } = axis else {
            return Err(CertError::RouteMismatch);
        };
        m.pay(self.terms.len(), self.terms.len())?;
        let mut ready = Vec::with_capacity(self.terms.len());
        for t in self.terms {
            ready.push(match t {
                Term::Variable { name } => {
                    m.pay(name.len(), 0)?;
                    values.contains_key(name.as_str())
                }
                Term::Apply { args, .. } => {
                    m.pay(args.len(), 0)?;
                    args.iter().all(|i| ready[*i as usize])
                }
                _ => true,
            });
        }
        for &i in rows {
            if ready[i as usize] {
                intersect(&mut valid, self.read(i as usize, axis, m)?, m)?;
            }
        }
        Ok(valid)
    }

    fn result(&self, i: usize) -> Result<&Value> {
        self.cache
            .get(i)
            .and_then(Option::as_ref)
            .ok_or(CertError::InvalidTargetArity)
    }

    /// The environment only grows. A node is cached once all its arguments
    /// are known. Any read of a later coordinate rejects the proposed order,
    /// even inside an expression whose multiplier is zero.
    fn read(&mut self, root: usize, axis: &Axis<'_>, m: &mut Meter<'_>) -> Result<&Value> {
        m.pay(1, 64)?;
        let mut stack = vec![(root, false)];
        while let Some((i, ready)) = stack.pop() {
            if self.cache[i].is_some() {
                continue;
            }
            let t = &self.terms[i];
            let args = match t {
                Term::Apply { args, .. } => args.as_slice(),
                _ => &[],
            };
            if !ready && !args.is_empty() {
                m.pay(args.len(), args.len().saturating_mul(64))?;
                stack.push((i, true));
                stack.extend(args.iter().map(|j| (*j as usize, false)));
                continue;
            }
            let operands = args
                .iter()
                .map(|j| self.result(*j as usize))
                .collect::<Result<Vec<_>>>()?;
            let value = expression::node(t, &operands, axis, self.line, m, true)?;
            self.cache[i] = Some(value);
        }
        self.result(root)
    }
}

fn take_row(rows: &[[usize; 2]], row: usize, used: &mut [bool]) -> Result<[usize; 2]> {
    let pair = rows.get(row).ok_or(CertError::InvalidTargetArity)?;
    if std::mem::replace(&mut used[row], true) {
        return Err(CertError::InvalidTargetArity);
    }
    Ok(*pair)
}

struct Plan<'a> {
    names: &'a [String],
    rows: Vec<[usize; 2]>,
    used: Vec<bool>,
    walk: start::Walk<'a>,
}

impl<'a> Plan<'a> {
    fn binding<'e>(
        &mut self,
        eval: &mut Evaluator<'e>,
        axis: &Axis<'a>,
        index: usize,
        bind: &Binding,
        m: &mut Meter<'_>,
    ) -> Result<(&'e str, Scalar, Vec<Q>)>
    where
        'a: 'e,
    {
        // A product with no direct component closes this path. Check
        // all remaining row and column references, using placeholders
        // only after the current axis mask has become empty.
        let closed = self.walk.closed();
        let empty = |name: &'e str| Ok((name, Scalar::new(vec![], eval.line), vec![]));
        if closed {
            m.pay(eval.line.len(), eval.line.len())?;
        }
        let names = self.names;
        let used = &mut self.used;
        let rows = &self.rows;
        match bind {
            Binding::Polynomial { column, row } => {
                let name = names.get(*column).ok_or(CertError::InvalidTargetArity)?;
                let pair = take_row(rows, *row, used)?;
                if closed {
                    return empty(name);
                }
                let pick = self.walk.pick(index, *column, m)?;
                if self.walk.inherited(index) {
                    let y = self.walk.follow(names, pick, axis, eval.line, m)?;
                    return Ok((name, y, vec![]));
                }
                let (s, roots) = product::solve(eval, axis, name, pair, pick, m)?;
                Ok((name, s, roots))
            }
            Binding::Linear {
                column,
                rows: selected,
            } => {
                let name = names.get(*column).ok_or(CertError::InvalidTargetArity)?;
                let chosen = pivot::select(selected, rows, used, m)?;
                if closed {
                    return empty(name);
                }
                let (s, roots) =
                    pivot::solve(eval, axis, name, &chosen, !self.walk.inherited(index), m)?;
                Ok((name, s, roots))
            }
            Binding::Explicit { row, target } => {
                let [l, r] = take_row(rows, *row, used)?;
                let (lhs, rhs) = match target {
                    Side::Left => (l, r),
                    Side::Right => (r, l),
                };
                let Term::Variable { name } = &eval.terms[lhs] else {
                    return Err(CertError::InvalidTargetArity);
                };
                if closed {
                    return empty(name);
                }
                let Value::Scalar(s) = eval.read(rhs, axis, m)? else {
                    return Err(CertError::UnsupportedOperator);
                };
                Ok((name, s.duplicate(m)?, vec![]))
            }
        }
    }
}

pub(super) struct ProjectionResult<'a> {
    pub axis: Axis<'a>,
    pub values: Vec<Coordinate>,
    pub children: Vec<Start<'a>>,
}

pub(super) struct Evidence<'a> {
    pub splits: &'a [super::Split],
    pub block: Option<&'a super::Block>,
}

pub(super) fn check<'a>(
    system: &'a linear::Request,
    coordinate: usize,
    bindings: &[Binding],
    start: Option<Start<'a>>,
    evidence: Evidence<'a>,
    line: &Line,
    m: &mut Meter<'_>,
) -> Result<ProjectionResult<'a>> {
    let names = system.indices(m)?;
    let mut walk = start::Walk::new(coordinate, start, evidence.splits);
    m.pay(line.len(), line.len().saturating_mul(2))?;
    let (origin, t, valid) = walk.rewind(line, m)?;
    let free = system
        .variables
        .get(origin)
        .ok_or(CertError::InvalidTargetArity)?;
    if bindings.len() >= names.len() {
        return Err(CertError::InvalidTargetArity);
    }
    let rows = equations(&system.input, m)?;
    m.pay(names.len(), names.len().saturating_mul(256))?;
    let mut axis = Axis::Graph {
        values: BTreeMap::from([(free.as_str(), t)]),
        valid,
    };
    let mut eval = Evaluator::new(&system.input.terms, line, m)?;
    let (begin, used) = walk.restore(&mut axis, line, rows.len(), m)?;
    let mut plan = Plan {
        names: &system.variables,
        rows,
        used,
        walk,
    };
    for (i, bind) in bindings.iter().enumerate().skip(begin) {
        let (name, s, roots) = plan.binding(&mut eval, &axis, i, bind, m)?;
        m.pay(name.len(), 0)?;
        // The linear request reserves index zero for its constant.
        let (&name, &column) = names
            .get_key_value(name)
            .ok_or(CertError::InvalidTargetArity)?;
        // Freeze the prefix before inserting this quotient. Its poles
        // include the points where another coordinate is free.
        plan.walk
            .fibers(i, column - 1, &axis, &plan.used, roots, m)?;
        let Axis::Graph { values, valid } = &mut axis else {
            return Err(CertError::RouteMismatch);
        };
        s.require_defined(valid, line, m)?;
        if values.insert(name, s).is_some() {
            return Err(CertError::InvalidTargetArity);
        }
    }
    plan.complete(&mut eval, &mut axis, bindings.len(), evidence.block, m)?;
    let values = finish(&mut eval, &mut axis, &system.variables, m)?;
    Ok(ProjectionResult {
        axis,
        values,
        children: plan.walk.finish()?,
    })
}

fn intersect(valid: &mut [bool], value: &Value, m: &mut Meter<'_>) -> Result<()> {
    let Value::Predicate(test) = value else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    m.pay(valid.len(), 0)?;
    for (ok, state) in valid.iter_mut().zip(test) {
        *ok &= *state == State::True;
    }
    Ok(())
}

fn finish(
    eval: &mut Evaluator<'_>,
    axis: &mut Axis<'_>,
    names: &[String],
    m: &mut Meter<'_>,
) -> Result<Vec<Coordinate>> {
    let root = eval.terms.len() - 1;
    let test = eval.read(root, axis, m)?;
    let Axis::Graph { values, valid } = axis else {
        return Err(CertError::RouteMismatch);
    };
    intersect(valid, test, m)?;
    coordinates(values, names, m)
}

fn coordinates(
    values: &BTreeMap<&str, Scalar>,
    names: &[String],
    m: &mut Meter<'_>,
) -> Result<Vec<Coordinate>> {
    m.pay(
        names.len(),
        names.len().saturating_mul(size_of::<Coordinate>()),
    )?;
    let mut coordinates = Vec::with_capacity(names.len());
    for name in names {
        let (p, q) = values
            .get(name.as_str())
            .ok_or(CertError::InvalidTargetArity)?
            .parts();
        coordinates.push(Coordinate {
            numerator: analysis::encode(p, m)?,
            denominator: analysis::encode(q, m)?,
        });
    }
    Ok(coordinates)
}
