//! Independent evaluation of the submitted program. Numerators stay
//! unreduced. Definedness travels alongside them even for zero powers.

mod logarithm;
mod radical;
mod same_base;
mod scalar;
mod tower;

use super::{
    Meter, Op, Program, Result, State, Term,
    arithmetic::{P, constant, decimal},
    basis::SignDomain,
    section::Axis,
};
use crate::{CertError, ExactRat as Q};
use State::{False, True, Undefined};

mod power;
use power::Form;

#[derive(Clone, Debug)]
pub(super) struct Scalar {
    p: P,
    q: P,
    valid: Vec<bool>,
    form: Form,
}

impl Scalar {
    pub(super) fn require_defined(
        &self,
        valid: &mut [bool],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        self.plain()?;
        m.pay(valid.len(), 0)?;
        for (ok, v) in valid.iter_mut().zip(&self.valid) {
            *ok &= *v;
        }
        restrict(valid, &line.signs(&self.q, m)?);
        Ok(())
    }

    pub(super) fn into_polynomial(self, m: &mut Meter<'_>) -> Result<P> {
        self.plain()?;
        m.pay(self.valid.len(), 0)?;
        if self.q.len() != 1 || self.valid.iter().any(|v| !*v) {
            return Err(CertError::UnsupportedOperator);
        }
        if self.q[0] == Q::one() {
            Ok(self.p)
        } else {
            Ok(m.divide(&self.p, &self.q)?.0)
        }
    }

    pub(super) fn parts(&self) -> (&P, &P) {
        (&self.p, &self.q)
    }
}

fn restrict(valid: &mut [bool], signs: &[i8]) {
    for (v, s) in valid.iter_mut().zip(signs) {
        *v &= *s != 0;
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct OrderingCell {
    pub left: bool,
    pub right: bool,
    pub difference: i8,
}

impl OrderingCell {
    fn test(self, op: Op) -> Result<State> {
        if !self.left || !self.right {
            return Ok(Undefined);
        }
        let yes = match op {
            Op::Equal => self.difference == 0,
            Op::NotEqual => self.difference != 0,
            Op::Less => self.difference < 0,
            Op::LessEqual => self.difference <= 0,
            Op::Greater => self.difference > 0,
            Op::GreaterEqual => self.difference >= 0,
            _ => return Err(CertError::UnsupportedOperator),
        };
        Ok(if yes { True } else { False })
    }
}

#[derive(Debug)]
pub(super) enum Value {
    Scalar(Scalar),
    SameBase(Box<same_base::SameBase>),
    Radical(Box<radical::Radical>),
    Log(Box<logarithm::Log>),
    Predicate(Vec<State>),
    Reals,
}

fn not(v: State) -> State {
    match v {
        True => False,
        False => True,
        _ => Undefined,
    }
}
fn and(l: State, r: State) -> State {
    match (l, r) {
        (False, _) | (_, False) => False,
        (True, True) => True,
        _ => Undefined,
    }
}
fn logic(op: Op, l: State, r: State) -> State {
    match op {
        Op::And => and(l, r),
        Op::Or => not(and(not(l), not(r))),
        Op::Implies => not(and(l, not(r))),
        Op::Equivalent if l == Undefined || r == Undefined => Undefined,
        Op::Equivalent => {
            if l == r {
                True
            } else {
                False
            }
        }
        _ => Undefined,
    }
}

fn restrict_dep(
    valid: &mut [bool],
    dependency: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<()> {
    match dependency {
        Value::Log(x) => {
            for (v, ok) in valid.iter_mut().zip(x.defined_mask(line, m)?) {
                *v &= ok;
            }
        }
        Value::SameBase(x) => {
            for (v, ok) in valid.iter_mut().zip(x.defined_mask(line, m)?) {
                *v &= ok;
            }
        }
        Value::Radical(x) => restrict(valid, &x.scale),
        Value::Scalar(arg) => {
            for (v, ok) in valid.iter_mut().zip(&arg.valid) {
                *v &= *ok;
            }
            restrict(valid, &line.signs(&arg.q, m)?);
        }
        _ => return Err(CertError::UnsupportedOperator),
    }
    Ok(())
}

fn require(
    value: &Value,
    operands: &[&Value],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    m.pay(line.len(), line.len().saturating_mul(4))?;
    let mut valid = vec![true; line.len()];
    for dependency in operands {
        m.pay(line.len(), 0)?;
        restrict_dep(&mut valid, dependency, line, m)?;
    }
    Ok(match value {
        Value::Log(x) => {
            let mut out = x.duplicate(m)?;
            out.restrict_valid(&valid);
            Value::Log(Box::new(out))
        }
        Value::SameBase(x) => {
            let mut out = x.duplicate(m)?;
            for (v, ok) in out.valid.iter_mut().zip(valid) {
                *v &= ok;
            }
            Value::SameBase(Box::new(out))
        }
        Value::Radical(x) => {
            let mut out = x.duplicate(m)?;
            for (s, v) in out.scale.iter_mut().zip(valid) {
                if !v {
                    *s = 0;
                }
            }
            Value::Radical(Box::new(out))
        }
        Value::Scalar(x) => {
            let mut out = x.duplicate(m)?;
            for (v, ok) in out.valid.iter_mut().zip(valid) {
                *v &= ok;
            }
            Value::Scalar(out)
        }
        Value::Predicate(test) => Value::Predicate(
            test.iter()
                .zip(valid)
                .map(|(value, ok)| if ok { *value } else { Undefined })
                .collect(),
        ),
        _ => return Err(CertError::UnsupportedOperator),
    })
}

fn apply_log(
    op: Op,
    args: &[&Value],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let out = match (op, args) {
        (Op::Ln, [x]) => Value::Log(Box::new(logarithm::Log::read(x, None, line, m)?)),
        (Op::Log, [b, x]) => Value::Log(Box::new(logarithm::Log::read(x, Some(b), line, m)?)),
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [a, d])
            if matches!(a, Value::Log(_)) || matches!(d, Value::Log(_)) =>
        {
            Value::Log(Box::new(logarithm::Log::binary(op, a, d, line, m)?))
        }
        (Op::Negate | Op::Abs, [Value::Log(a)]) => {
            Value::Log(Box::new(logarithm::Log::unary(op, a, line, m)?))
        }
        (Op::Power, [Value::Log(a), Value::Scalar(n)]) => {
            Value::Log(Box::new(logarithm::Log::power(a, n, line, m)?))
        }
        (Op::Element, [Value::Log(x), Value::Reals]) => Value::Predicate(
            x.defined_mask(line, m)?
                .into_iter()
                .map(|ok| if ok { True } else { Undefined })
                .collect(),
        ),
        _ => return Ok(None),
    };
    Ok(Some(out))
}

fn apply(op: Op, args: &[&Value], line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Value> {
    use Value::{Predicate as B, Reals, Scalar as S};
    if let Some(value) = apply_log(op, args, line, m)? {
        return Ok(value);
    }
    let result = match (op, args) {
        (Op::Element, [Value::SameBase(x), Reals]) => B(x
            .defined_mask(line, m)?
            .into_iter()
            .map(|ok| if ok { True } else { Undefined })
            .collect()),
        (Op::Element, [Value::Radical(x), Reals]) => B(x
            .scale
            .iter()
            .map(|&s| if s == 0 { Undefined } else { True })
            .collect()),
        (Op::Require, [value, rest @ ..]) if !rest.is_empty() => require(value, rest, line, m)?,
        (
            Op::Equal | Op::NotEqual | Op::Less | Op::LessEqual | Op::Greater | Op::GreaterEqual,
            [x, y],
        ) => B(x
            .compare(y, line, m)?
            .into_iter()
            .map(|value| value.test(op))
            .collect::<Result<_>>()?),
        (Op::Element, [S(x), Reals]) => B(x
            .signs(line, m)?
            .iter()
            .map(|v| if v.is_some() { True } else { Undefined })
            .collect()),
        (Op::Not, [B(v)]) => B(v.iter().copied().map(not).collect()),
        (Op::And | Op::Or | Op::Implies | Op::Equivalent, [B(a), B(d)]) => {
            B(a.iter().zip(d).map(|(x, y)| logic(op, *x, *y)).collect())
        }
        (Op::System, rows) if !rows.is_empty() => {
            let mut cells = vec![True; line.len()];
            for row in rows {
                let B(t) = row else {
                    return Err(CertError::UnsupportedOperator);
                };
                m.pay(t.len(), 0)?;
                for (s, r) in cells.iter_mut().zip(t) {
                    *s = and(*s, *r);
                }
            }
            B(cells)
        }
        _ => return Value::arithmetic(op, args, line, m),
    };
    Ok(result)
}

pub(super) fn read(
    program: &Program,
    var: &Axis<'_>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
    differentiate: bool,
) -> Result<Value> {
    let root = evaluate(program, var, line, m, differentiate)?;
    finish_program(root, differentiate, m)
}

/// A rational function with its original definedness, before reduction.
/// A radical at an intermediate node would require more domain reasoning.
pub(super) fn rational_parts(
    program: &Program,
    var: &Axis<'_>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<(P, P, Vec<bool>)> {
    let Value::Scalar(s) = evaluate(program, var, line, m, true)? else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    s.plain()?;
    Ok((s.p, s.q, s.valid))
}

fn evaluate(
    program: &Program,
    var: &Axis<'_>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
    open_domain: bool,
) -> Result<Value> {
    program.evaluate(m, |t, operands, m| {
        node(t, operands, var, line, m, open_domain)
    })
}

/// All real programs use the same domain and operation rules, including
/// the right sides of a triangular system evaluated in dependency order.
pub(super) fn node(
    t: &Term,
    operands: &[&Value],
    var: &Axis<'_>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
    open_domain: bool,
) -> Result<Value> {
    m.pay(line.len(), line.len().saturating_mul(2))?;
    let v = match t {
        Term::Variable { name } => Value::Scalar(var.coordinate(name, line, m)?),
        Term::Reals => Value::Reals,
        Term::Number { decimal: text } => {
            Value::Scalar(Scalar::new(constant(decimal(text, m)?), line))
        }
        Term::Apply { op, .. } => apply(*op, operands, line, m)?,
    };
    // A squared radical could otherwise masquerade as an ordinary
    // quotient with a closed endpoint. This rule assumes an open domain.
    if open_domain
        && (matches!(&v, Value::Radical(_) | Value::SameBase(_) | Value::Log(_))
            || matches!(&v,Value::Scalar(s) if s.form.partial()))
    {
        return Err(CertError::UnsupportedOperator);
    }
    Ok(v)
}

fn finish_program(root: Value, differentiate: bool, m: &mut Meter<'_>) -> Result<Value> {
    if !differentiate {
        return Ok(root);
    }
    let Value::Scalar(x) = root else {
        return Err(CertError::ProblemConclusionMismatch);
    };
    Ok(Value::Scalar(x.derivative(m)?))
}
