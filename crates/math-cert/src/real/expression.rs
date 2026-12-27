//! Independent evaluation of the submitted program. Numerators stay
//! unreduced. Definedness travels alongside them even for zero powers.

use super::{
    Meter, Op, Program, Result, State, Term,
    arithmetic::{P, constant, decimal},
    basis::SignDomain,
};
use crate::{CertError, ExactRat as Q};
use State::{False, True, Undefined};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Form {
    Plain,
    Abs,
    Sqrt,
}

#[derive(Clone, Debug)]
pub(super) struct Scalar {
    p: P,
    q: P,
    valid: Vec<bool>,
    form: Form,
}

impl Scalar {
    fn new(p: P, line: &dyn SignDomain) -> Self {
        Self {
            p,
            q: vec![Q::one()],
            valid: vec![true; line.len()],
            form: Form::Plain,
        }
    }
    fn checked(p: P, q: P, valid: Vec<bool>) -> Self {
        if q.is_empty() || valid.iter().all(|v| !*v) {
            return Self {
                p: vec![],
                q: vec![Q::one()],
                valid: vec![false; valid.len()],
                form: Form::Plain,
            };
        }
        Self {
            p,
            q,
            valid,
            form: Form::Plain,
        }
    }

    /// Differentiate the unreduced pair. All original undefined points
    /// remain excluded, even when both polynomials share a factor.
    fn derivative(self, m: &mut Meter<'_>) -> Result<Self> {
        self.plain()?;
        let numerator = m.quotient_numerator(&self.p, &self.q)?;
        let denominator = m.product(&self.q, &self.q)?;
        Ok(Self::checked(numerator, denominator, self.valid))
    }

    pub(super) fn at_point(self) -> Result<Option<(P, P)>> {
        self.plain()?;
        match self.valid.as_slice() {
            [true] => Ok(Some((self.p, self.q))),
            [false] => Ok(None),
            _ => Err(CertError::InvalidTargetArity),
        }
    }

    fn plain(&self) -> Result<()> {
        if self.form != Form::Plain {
            return Err(CertError::UnsupportedOperator);
        }
        Ok(())
    }

    fn constant(&self, m: &mut Meter<'_>) -> Result<Q> {
        self.plain()?;
        if self.valid.iter().any(|v| !*v) || self.p.len() > 1 || self.q.len() != 1 {
            return Err(CertError::UnsupportedOperator);
        }
        self.p
            .first()
            .cloned()
            .unwrap_or_else(Q::zero)
            .checked_div(&self.q[0], m.bits())
    }

    fn unary(&self, op: Op, m: &mut Meter<'_>) -> Result<Self> {
        self.plain()?;
        m.coefficients(self.p.len())?;
        m.coefficients(self.q.len())?;
        let mut result = self.clone();
        match op {
            Op::Negate => result.p.iter_mut().for_each(|x| *x = x.neg()),
            Op::Sqrt => result.form = Form::Sqrt,
            Op::Abs => result.form = Form::Abs,
            _ => return Err(CertError::UnsupportedOperator),
        }
        Ok(result)
    }

    fn pow(&self, exponent: &Self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Self> {
        let exponent = exponent.constant(m)?.canonical();
        if exponent == "1/2" {
            return self.unary(Op::Sqrt, m);
        }
        let n = exponent
            .parse::<i64>()
            .map_err(|_| CertError::UnsupportedOperator)?;
        let mut valid = self.valid.clone();
        let n = match self.form {
            Form::Sqrt if n % 2 == 0 => {
                // Check the unsquared radical on every cell, including
                // the boundary and any poles inherited from its operand.
                m.pay(line.len(), line.len())?;
                for (v, sign) in valid.iter_mut().zip(self.signs(line, m)?) {
                    *v = sign.is_some();
                }
                n / 2
            }
            Form::Abs if n % 2 == 0 => n,
            Form::Plain => n,
            _ => return Err(CertError::UnsupportedOperator),
        };
        let magnitude =
            u32::try_from(n.unsigned_abs()).map_err(|_| CertError::BudgetExceeded("exponent"))?;
        if n <= 0 {
            restrict(&mut valid, &line.signs(&self.p, m)?);
        }
        let (p, q) = if n < 0 {
            (&self.q, &self.p)
        } else {
            (&self.p, &self.q)
        };
        Ok(Self::checked(
            m.power(p, magnitude)?,
            m.power(q, magnitude)?,
            valid,
        ))
    }

    fn binary(&self, op: Op, r: &Self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Self> {
        self.plain()?;
        r.plain()?;
        let mut valid = self
            .valid
            .iter()
            .zip(&r.valid)
            .map(|(x, y)| *x && *y)
            .collect::<Vec<_>>();
        let (p, q) = match op {
            Op::Add | Op::Subtract => {
                let a = m.product(&self.p, &r.q)?;
                let b = m.product(&r.p, &self.q)?;
                (
                    m.combine(&a, &b, op == Op::Subtract)?,
                    m.product(&self.q, &r.q)?,
                )
            }
            Op::Multiply => (m.product(&self.p, &r.p)?, m.product(&self.q, &r.q)?),
            Op::Divide => {
                restrict(&mut valid, &line.signs(&r.p, m)?);
                (m.product(&self.p, &r.q)?, m.product(&self.q, &r.p)?)
            }
            _ => return Err(CertError::UnsupportedOperator),
        };
        Ok(Self::checked(p, q, valid))
    }

    fn squared(&self, m: &mut Meter<'_>) -> Result<P> {
        let second = if self.form == Form::Sqrt {
            &self.q
        } else {
            &self.p
        };
        m.product(&self.p, second)
    }

    pub(super) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let p = line.signs(&self.p, m)?;
        let q = line.signs(&self.q, m)?;
        Ok((0..line.len())
            .map(|i| {
                if !self.valid[i] || q[i] == 0 {
                    return None;
                }
                let sign = p[i] * q[i];
                match self.form {
                    Form::Plain => Some(sign),
                    Form::Sqrt => (sign >= 0).then_some(sign),
                    Form::Abs => Some(sign.abs()),
                }
            })
            .collect())
    }

    pub(super) fn compare(
        &self,
        r: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        m.pay(line.len(), line.len().saturating_mul(16))?;
        let both_plain = self.form == Form::Plain && r.form == Form::Plain;
        let (left, right) = if both_plain {
            (m.product(&self.p, &r.q)?, m.product(&r.p, &self.q)?)
        } else {
            let l = self.squared(m)?;
            let h = r.squared(m)?;
            let a = m.product(&r.q, &r.q)?;
            let b = m.product(&self.q, &self.q)?;
            (m.product(&l, &a)?, m.product(&h, &b)?)
        };
        let cmp = line.signs(&m.combine(&left, &right, true)?, m)?;
        if both_plain {
            let a = line.signs(&self.q, m)?;
            let b = line.signs(&r.q, m)?;
            return Ok((0..line.len())
                .map(|i| OrderingCell {
                    left: self.valid[i] && a[i] != 0,
                    right: r.valid[i] && b[i] != 0,
                    difference: cmp[i] * a[i] * b[i],
                })
                .collect());
        }
        let lhs = self.signs(line, m)?;
        let rhs = r.signs(line, m)?;
        Ok((0..line.len())
            .map(|i| {
                let difference = match (lhs[i], rhs[i]) {
                    (Some(a), Some(b)) if a == b => a * cmp[i],
                    (Some(a), Some(b)) => (a - b).signum(),
                    _ => 0,
                };
                OrderingCell {
                    left: lhs[i].is_some(),
                    right: rhs[i].is_some(),
                    difference,
                }
            })
            .collect())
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
        let Value::Scalar(arg) = dependency else {
            return Err(CertError::UnsupportedOperator);
        };
        if arg.form == Form::Sqrt {
            for (v, s) in valid.iter_mut().zip(arg.signs(line, m)?) {
                *v &= s.is_some();
            }
        } else {
            for (v, ok) in valid.iter_mut().zip(&arg.valid) {
                *v &= *ok;
            }
            restrict(&mut valid, &line.signs(&arg.q, m)?);
        }
    }
    Ok(match value {
        Value::Scalar(x) => {
            m.coefficients(x.p.len())?;
            m.coefficients(x.q.len())?;
            let mut out = x.clone();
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

fn apply(op: Op, args: &[&Value], line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Value> {
    use Value::{Predicate as B, Reals, Scalar as S};
    let result = match (op, args) {
        (Op::Negate | Op::Abs | Op::Sqrt, [S(x)]) => S(x.unary(op, m)?),
        (Op::Root, [S(n), S(x)]) if n.constant(m)?.canonical() == "2" => S(x.unary(Op::Sqrt, m)?),
        (Op::Power, [S(x), S(y)]) => S(x.pow(y, line, m)?),
        (Op::Require, [value, rest @ ..]) if !rest.is_empty() => require(value, rest, line, m)?,
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [S(x), S(y)]) => {
            S(x.binary(op, y, line, m)?)
        }
        (
            Op::Equal | Op::NotEqual | Op::Less | Op::LessEqual | Op::Greater | Op::GreaterEqual,
            [S(x), S(y)],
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
        _ => return Err(CertError::UnsupportedOperator),
    };
    Ok(result)
}

pub(super) fn read(
    program: &Program,
    var: &str,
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
    var: &str,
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
    var: &str,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
    open_domain: bool,
) -> Result<Value> {
    program.evaluate(m, |t, operands, m| {
        m.pay(line.len(), line.len().saturating_mul(2))?;
        let v = match t {
            Term::Variable { name } if name == var => {
                Value::Scalar(Scalar::new(vec![Q::zero(), Q::one()], line))
            }
            Term::Variable { name } => return Err(CertError::UnboundVariable(name.clone())),
            Term::Reals => Value::Reals,
            Term::Number { decimal: text } => {
                Value::Scalar(Scalar::new(constant(decimal(text, m)?), line))
            }
            Term::Apply { op, .. } => apply(*op, operands, line, m)?,
        };
        // A squared radical could otherwise masquerade as an ordinary
        // quotient with a closed endpoint. This rule assumes an open domain.
        if open_domain
            && matches!(
                v,
                Value::Scalar(Scalar {
                    form: Form::Sqrt,
                    ..
                })
            )
        {
            return Err(CertError::UnsupportedOperator);
        }
        Ok(v)
    })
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
