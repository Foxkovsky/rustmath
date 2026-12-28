//! Independent replay of an ordered set of rational definitions. Every
//! definition names a side of an original row. Unused rows still constrain
//! the domain, including rows which become identities with holes.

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

fn definition<'a>(
    terms: &'a [Term],
    rows: &[[usize; 2]],
    Binding { row, target }: Binding,
    used: &mut [bool],
) -> Result<(&'a str, usize)> {
    let &[l, r] = rows.get(row).ok_or(CertError::InvalidTargetArity)?;
    if std::mem::replace(&mut used[row], true) {
        return Err(CertError::InvalidTargetArity);
    }
    let (lhs, rhs) = match target {
        Side::Left => (l, r),
        Side::Right => (r, l),
    };
    let Term::Variable { name } = &terms[lhs] else {
        return Err(CertError::InvalidTargetArity);
    };

    Ok((name.as_str(), rhs))
}

pub(super) fn check<'a>(
    system: &'a linear::Request,
    coordinate: usize,
    bindings: &[Binding],
    line: &Line,
    m: &mut Meter<'_>,
) -> Result<(Axis<'a>, Vec<Coordinate>)> {
    let names = system.indices(m)?;
    let free = system
        .variables
        .get(coordinate)
        .ok_or(CertError::InvalidTargetArity)?;
    if bindings.len() != names.len() - 1 {
        return Err(CertError::InvalidTargetArity);
    }
    let rows = equations(&system.input, m)?;
    m.pay(names.len(), names.len().saturating_mul(256))?;
    m.pay(line.len(), line.len().saturating_mul(2))?;
    let t = Scalar::new(vec![Q::zero(), Q::one()], line);
    let mut axis = Axis::Graph {
        values: BTreeMap::from([(free.as_str(), t)]),
        valid: vec![true; line.len()],
    };
    let terms = &system.input.terms;
    let mut eval = Evaluator::new(terms, line, m)?;
    m.pay(rows.len(), rows.len())?;
    let mut used = vec![false; rows.len()];
    for &binding in bindings {
        let (name, rhs) = definition(terms, &rows, binding, &mut used)?;
        m.pay(name.len(), 0)?;
        if !names.contains_key(name) {
            return Err(CertError::InvalidTargetArity);
        }
        let Value::Scalar(s) = eval.read(rhs, &axis, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        let Axis::Graph { values, valid } = &mut axis else {
            return Err(CertError::RouteMismatch);
        };
        s.require_defined(valid, line, m)?;
        if values.insert(name, s.duplicate(m)?).is_some() {
            return Err(CertError::InvalidTargetArity);
        }
    }
    let coordinates = finish(&mut eval, &mut axis, &system.variables, m)?;
    Ok((axis, coordinates))
}

fn finish(
    eval: &mut Evaluator<'_>,
    axis: &mut Axis<'_>,
    names: &[String],
    m: &mut Meter<'_>,
) -> Result<Vec<Coordinate>> {
    let root = eval.terms.len() - 1;
    let len = eval.line.len();
    let Value::Predicate(test) = eval.read(root, axis, m)? else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    let Axis::Graph { values, valid } = axis else {
        return Err(CertError::RouteMismatch);
    };
    m.pay(len, 0)?;
    for (ok, state) in valid.iter_mut().zip(test) {
        *ok &= *state == State::True;
    }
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
