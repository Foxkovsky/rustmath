//! Independent evaluation of the submitted program. Numerators stay
//! unreduced. Definedness travels alongside them even for zero powers.

mod exp;
mod logarithm;
mod radical;
mod same_base;
mod scalar;
mod tower;
mod trans_rad;
mod trans_rad_ops;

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
    Exp(Box<exp::Exp>),
    SurdExp(Box<exp::SurdExp>),
    VarExp(Box<exp::VarExp>),
    Factored(Box<exp::Factored>),
    TransRad(Box<trans_rad::TransRad>),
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

pub(super) fn mask_from_dependency(
    dependency: &Value,
    valid: &mut [bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<()> {
    let intersect = |valid: &mut [bool], mask: Vec<bool>| {
        for (v, ok) in valid.iter_mut().zip(mask) {
            *v &= ok;
        }
    };
    match dependency {
        Value::SameBase(x) => intersect(valid, x.defined_mask(line, m)?),
        Value::Exp(x) => intersect(valid, x.defined_mask(line, m)?),
        Value::SurdExp(x) => intersect(valid, x.defined_mask(line, m)?),
        Value::VarExp(x) => intersect(valid, x.defined_mask(m)?),
        Value::Factored(x) => intersect(valid, x.defined_mask(line, m)?),
        Value::TransRad(x) => intersect(valid, x.defined_mask(m)?),
        Value::Log(x) => intersect(valid, x.defined_mask(line, m)?),
        Value::Radical(x) => restrict(valid, &x.scale),
        Value::Scalar(arg) if arg.form == Form::PLAIN => {
            for (v, ok) in valid.iter_mut().zip(&arg.valid) {
                *v &= *ok;
            }
            restrict(valid, &line.signs(&arg.q, m)?);
        }
        Value::Scalar(arg) => {
            let mask = arg
                .signs(line, m)?
                .into_iter()
                .map(|s| s.is_some())
                .collect();
            intersect(valid, mask);
        }
        _ => return Err(CertError::UnsupportedOperator),
    }
    Ok(())
}

fn apply_valid_mask(dst: &mut [bool], valid: &[bool]) {
    dst.iter_mut().zip(valid).for_each(|(v, &ok)| *v &= ok);
}

fn mask_value(value: &Value, valid: &[bool], m: &mut Meter<'_>) -> Result<Value> {
    Ok(match value {
        Value::SameBase(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::SameBase(Box::new(out))
        }
        Value::Exp(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::Exp(Box::new(out))
        }
        Value::SurdExp(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::SurdExp(Box::new(out))
        }
        Value::VarExp(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::VarExp(Box::new(out))
        }
        Value::Factored(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::Factored(Box::new(out))
        }
        Value::TransRad(x) => {
            let mut out = x.duplicate(m)?;
            out.apply_mask(valid);
            Value::TransRad(Box::new(out))
        }
        Value::Log(x) => {
            let mut out = x.duplicate(m)?;
            out.apply_mask(valid, m)?;
            Value::Log(Box::new(out))
        }
        Value::Radical(x) => {
            let mut out = x.duplicate(m)?;
            out.mask_all(valid);
            Value::Radical(Box::new(out))
        }
        Value::Scalar(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::Scalar(out)
        }
        Value::Predicate(test) => Value::Predicate(
            test.iter()
                .zip(valid)
                .map(|(v, &ok)| if ok { *v } else { Undefined })
                .collect(),
        ),
        _ => return Err(CertError::UnsupportedOperator),
    })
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
        mask_from_dependency(dependency, &mut valid, line, m)?;
    }
    mask_value(value, &valid, m)
}

fn element_reals(value: &Value, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Value> {
    let to_state = |ok: bool| if ok { True } else { Undefined };
    let states = match value {
        Value::Log(x) => x.defined_mask(line, m)?.into_iter().map(to_state).collect(),
        Value::SameBase(x) => x.defined_mask(line, m)?.into_iter().map(to_state).collect(),
        Value::Exp(x) => x.defined_mask(line, m)?.into_iter().map(to_state).collect(),
        Value::SurdExp(x) => x.defined_mask(line, m)?.into_iter().map(to_state).collect(),
        Value::VarExp(x) => x.defined_mask(m)?.into_iter().map(to_state).collect(),
        Value::Factored(x) => x.defined_mask(line, m)?.into_iter().map(to_state).collect(),
        Value::TransRad(x) => x.defined_mask(m)?.into_iter().map(to_state).collect(),
        Value::Radical(x) => x.scale.iter().map(|&s| to_state(s != 0)).collect(),
        Value::Scalar(x) => x
            .signs(line, m)?
            .iter()
            .map(|v| to_state(v.is_some()))
            .collect(),
        _ => return Err(CertError::UnsupportedOperator),
    };
    Ok(Value::Predicate(states))
}

fn apply(op: Op, args: &[&Value], line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Value> {
    use Value::{Predicate as B, Reals};
    let result = match (op, args) {
        (Op::Ln, [x]) => logarithm::Log::read(x, None, line, m)?,
        (Op::Log, [b, x]) => logarithm::Log::read(x, Some(b), line, m)?,
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [a, d])
            if matches!(a, Value::TransRad(_)) || matches!(d, Value::TransRad(_)) =>
        {
            trans_rad::TransRad::combine(op, a, d, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [a, d])
            if matches!(a, Value::VarExp(_)) || matches!(d, Value::VarExp(_)) =>
        {
            exp::VarExp::combine(op, a, d, line, m)?
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [a, d])
            if matches!(a, Value::Log(_)) || matches!(d, Value::Log(_)) =>
        {
            logarithm::Log::binary(op, a, Some(d), line, m)?
        }
        (Op::Negate, [a @ Value::Log(_)]) => logarithm::Log::binary(op, a, None, line, m)?,
        (Op::Element, [x, Reals]) => element_reals(x, line, m)?,
        (Op::Require, [value, rest @ ..]) if !rest.is_empty() => require(value, rest, line, m)?,
        (
            Op::Equal | Op::NotEqual | Op::Less | Op::LessEqual | Op::Greater | Op::GreaterEqual,
            [x, y],
        ) => B(x
            .compare(y, line, m)?
            .into_iter()
            .map(|value| value.test(op))
            .collect::<Result<_>>()?),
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
        && (matches!(
            &v,
            Value::Radical(_)
                | Value::SameBase(_)
                | Value::Exp(_)
                | Value::SurdExp(_)
                | Value::VarExp(_)
                | Value::Factored(_)
                | Value::TransRad(_)
                | Value::Log(_)
        ) || matches!(&v,Value::Scalar(s) if s.form.partial()))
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

impl Value {
    pub(in crate::real) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        match self {
            Value::Scalar(s) => s.signs(line, m),
            Value::SameBase(x) => x.signs(line, m),
            Value::Exp(x) => x.signs(line, m),
            Value::SurdExp(x) => x.signs(line, m),
            Value::VarExp(x) => x.signs(m),
            Value::Factored(x) => x.signs(line, m),
            Value::TransRad(x) => x.signs(line, m),
            Value::Log(x) => x.signs(line, m),
            Value::Radical(x) => Ok(x
                .signed(line, m)?
                .into_iter()
                .zip(&x.scale)
                .map(|(s, &d)| (d != 0).then_some(s))
                .collect()),
            _ => Err(CertError::ProblemConclusionMismatch),
        }
    }

    pub(in crate::real) fn compare(
        &self,
        r: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        if let Some(cells) = exp::VarExp::try_compare(self, r, line, m)? {
            return Ok(cells);
        }
        if matches!(self, Value::Factored(_)) || matches!(r, Value::Factored(_)) {
            return exp::Factored::compare_values(self, r, line, m);
        }
        if let Some(cells) = trans_rad::TransRad::try_compare(self, r, line, m)? {
            return Ok(cells);
        }
        if matches!(self, Value::Log(_)) || matches!(r, Value::Log(_)) {
            return logarithm::Log::compare(self, r, line, m);
        }
        if matches!(self, Value::SurdExp(_)) || matches!(r, Value::SurdExp(_)) {
            return exp::SurdExp::compare_values(self, r, line, m);
        }
        if matches!(self, Value::Exp(_)) || matches!(r, Value::Exp(_)) {
            return exp::Exp::compare_values(self, r, line, m);
        }
        if let (Value::Scalar(a), Value::Scalar(b)) = (self, r) {
            return a.compare(b, line, m);
        }
        if (matches!(self, Value::SameBase(_)) || matches!(r, Value::SameBase(_)))
            && let Some(cells) = same_base::SameBase::compare_values(self, r, line, m)?
        {
            return Ok(cells);
        }
        let (mut a, b) = (self.extended(line, m)?, r.extended(line, m)?);
        m.pay(line.len(), line.len().saturating_mul(16))?;
        let mut out: Vec<_> = a
            .scale
            .iter()
            .zip(&b.scale)
            .map(|(&l, &r)| OrderingCell {
                left: l != 0,
                right: r != 0,
                difference: 0,
            })
            .collect();
        if out.iter().any(|c| c.left && c.right) {
            a.binary(Op::Subtract, b, line, m)?;
            for (cell, diff) in out.iter_mut().zip(a.signed(line, m)?) {
                cell.difference = diff;
            }
        }
        Ok(out)
    }
}
