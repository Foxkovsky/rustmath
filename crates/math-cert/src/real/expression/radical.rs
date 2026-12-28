//! Recover signs and partial domains in a tower of real square roots.
use super::tower::{self, DEPTH, Element, HEIGHT, Level, product, signs, sum};
use super::{CertError, Form, Meter, Op, OrderingCell, Q, Result, Scalar, SignDomain, Value};

#[derive(Debug, PartialEq, Eq)]
pub(in crate::real) struct Radical {
    levels: Vec<Level>,
    p: Element,
    q: Element,
    // Sign of the denominator, or zero when any source operand is undefined.
    pub(super) scale: Vec<i8>,
}

impl Radical {
    fn from_scalar(x: &Scalar, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Self> {
        let source = line.signs(&x.q, m)?;
        let (p, q) = if x.q.is_empty() {
            (vec![], vec![Q::one()])
        } else if x.q == [Q::one()] {
            (x.numerator_copy(m)?, vec![Q::one()])
        } else {
            super::super::arithmetic::reduce(&x.p, &x.q, m)?
        };
        let mut scale = line.signs(&q, m)?;
        for ((s, original), &valid) in scale.iter_mut().zip(source).zip(&x.valid) {
            if !valid || original == 0 {
                *s = 0;
            }
        }
        let mut out = Self {
            p: if p.is_empty() { vec![] } else { vec![p] },
            q: vec![q],
            scale,
            levels: vec![],
        };
        if x.form == Form::PLAIN {
            return Ok(out);
        }
        let sign = match (x.form.below, x.form.above) {
            (Some(l), Some(r)) if l == r => {
                out.attach(true, line, m)?;
                l
            }
            (Some(l), None) => {
                out.negate(m)?;
                l
            }
            (None, Some(r)) => r,
            (None, None) => 1,
            _ => return Err(CertError::UnsupportedOperator),
        };
        out.raise(i64::from(x.form.num), x.form.den, line, m)?;
        if sign < 0 {
            out.negate(m)?;
        }
        Ok(out)
    }

    pub(super) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        let count = self.levels.len();
        m.pay(count + 1, 128 + count * size_of::<Level>())?;
        let mut levels = Vec::with_capacity(count);
        for l in &self.levels {
            m.pay(l.branch.len(), l.branch.len())?;
            levels.push(Level {
                square: tower::copy(&l.square, m)?,
                scale: tower::copy(&l.scale, m)?,
                branch: l.branch.clone(),
            });
        }
        m.pay(self.scale.len(), self.scale.len())?;
        Ok(Self {
            levels,
            p: tower::copy(&self.p, m)?,
            q: tower::copy(&self.q, m)?,
            scale: self.scale.clone(),
        })
    }

    fn bind(&mut self, level: Level, m: &mut Meter<'_>) -> Result<usize> {
        let k = self.levels.len();
        m.pay((k + 1) * (level.square.len() + level.scale.len()), 0)?;
        if let Some(i) = self
            .levels
            .iter()
            .position(|v| v.square == level.square && v.scale == level.scale)
        {
            return Ok(i);
        }
        if k >= HEIGHT {
            return Err(DEPTH);
        }
        m.pay(1, 2 * size_of::<Level>())?;
        self.levels.push(level);
        Ok(k)
    }

    fn negate(&mut self, m: &mut Meter<'_>) -> Result<()> {
        self.p = sum(&[], &self.p, true, m)?;
        Ok(())
    }

    /// The numerator of a principal root of P/Q has the denominator's
    /// sign when P/Q is positive. Retain the zero branch separately.
    fn attach(&mut self, abs: bool, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<()> {
        let mut branch = signs(&self.p, &self.levels, line, m)?;
        for (s, d) in branch.iter_mut().zip(&mut self.scale) {
            if !abs && *s * *d < 0 {
                *d = 0;
            }
            if *s != 0 {
                *s = *d;
            }
        }
        let square = product(
            &self.p,
            if abs { &self.p } else { &self.q },
            &self.levels,
            m,
        )?;
        let scale = tower::copy(&self.q, m)?;
        let index = self.bind(
            Level {
                square,
                scale,
                branch,
            },
            m,
        )?;
        self.p = tower::generator(index, m)?;
        Ok(())
    }

    fn reciprocal(&mut self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<()> {
        for (d, s) in self
            .scale
            .iter_mut()
            .zip(signs(&self.p, &self.levels, line, m)?)
        {
            if *d != 0 {
                *d = s;
            }
        }
        std::mem::swap(&mut self.p, &mut self.q);
        Ok(())
    }

    fn raise(&mut self, p: i64, q: u32, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<()> {
        if !q.is_power_of_two() {
            return Err(CertError::UnsupportedOperator);
        }
        if p <= 0 {
            self.reciprocal(line, m)?;
        }
        for _ in 0..q.trailing_zeros() {
            self.attach(false, line, m)?;
        }
        let n = u32::try_from(p.unsigned_abs()).map_err(|_| DEPTH)?;
        if n != 1 {
            self.p = tower::power(std::mem::take(&mut self.p), n, &self.levels, m)?;
            self.q = tower::power(std::mem::take(&mut self.q), n, &self.levels, m)?;
            if n.is_multiple_of(2) {
                self.scale.iter_mut().for_each(|s| *s = s.abs());
            }
        }
        Ok(())
    }

    /// Shared squares alone do not ensure the same sign. The defining
    /// denominator must agree as well.
    fn binary(
        &mut self,
        op: Op,
        mut r: Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        if op == Op::Divide {
            r.reciprocal(line, m)?;
        }
        let mut indices = [0; HEIGHT];
        let count = r.levels.len();
        for (i, level) in r.levels.into_iter().enumerate() {
            let square = tower::rename(level.square, &indices[..i], m)?;
            let scale = tower::rename(level.scale, &indices[..i], m)?;
            indices[i] = self.bind(
                Level {
                    square,
                    scale,
                    branch: level.branch,
                },
                m,
            )?;
            if indices[..i].contains(&indices[i]) {
                return Err(CertError::NonCanonicalWitness);
            }
        }
        r.p = tower::rename(r.p, &indices[..count], m)?;
        r.q = tower::rename(r.q, &indices[..count], m)?;
        let levels = &self.levels;
        self.p = match op {
            Op::Add | Op::Subtract => {
                let a = product(&self.p, &r.q, levels, m)?;
                let b = product(&self.q, &r.p, levels, m)?;
                sum(&a, &b, op == Op::Subtract, m)?
            }
            Op::Multiply | Op::Divide => product(&self.p, &r.p, levels, m)?,
            _ => return Err(CertError::UnsupportedOperator),
        };
        self.q = product(&self.q, &r.q, levels, m)?;
        for (d, t) in self.scale.iter_mut().zip(r.scale) {
            *d *= t;
        }
        Ok(())
    }

    fn signed(&self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Vec<i8>> {
        let mut out = signs(&self.p, &self.levels, line, m)?;
        for (s, d) in out.iter_mut().zip(&self.scale) {
            *s *= d;
        }
        Ok(out)
    }
}

impl Value {
    fn extended(&self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Radical> {
        match self {
            Value::Scalar(s) => Radical::from_scalar(s, line, m),
            Value::Radical(x) => x.duplicate(m),
            _ => Err(CertError::UnsupportedOperator),
        }
    }

    pub(super) fn arithmetic(
        op: Op,
        args: &[&Self],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        use Value::{Radical as R, Scalar as S};
        let mut a = match (op, args) {
            (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [S(x), S(y)])
                if x.form == Form::PLAIN && y.form == Form::PLAIN =>
            {
                return Ok(S(x.binary(op, y, line, m)?));
            }
            (Op::Negate | Op::Abs, [S(x)]) => return Ok(S(x.unary(op, m)?)),
            (Op::Sqrt, [S(x)]) => return Ok(S(x.power(1, 2, line, m)?)),
            (Op::Root, [S(n), x]) => {
                let (p, q) = n.constant(m)?.exponent()?;
                if q != 1 || p <= 0 {
                    return Err(CertError::UnsupportedOperator);
                }
                let index = u32::try_from(p).map_err(|_| DEPTH)?;
                if let S(s) = x {
                    return Ok(S(s.power(1, index, line, m)?));
                }
                let mut a = x.extended(line, m)?;
                a.raise(1, index, line, m)?;
                a
            }
            (Op::Power, [x, S(n)]) => {
                let (p, q) = n.constant(m)?.exponent()?;
                if let S(s) = x {
                    return Ok(S(s.power(p, q, line, m)?));
                }
                let mut a = x.extended(line, m)?;
                a.raise(p, q, line, m)?;
                a
            }
            (Op::Negate | Op::Abs | Op::Sqrt, [R(x)]) => x.duplicate(m)?,
            (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [x, y]) => {
                let mut a = x.extended(line, m)?;
                a.binary(op, y.extended(line, m)?, line, m)?;
                a
            }
            _ => return Err(CertError::UnsupportedOperator),
        };
        match op {
            Op::Negate => a.negate(m)?,
            Op::Abs | Op::Sqrt => a.attach(op == Op::Abs, line, m)?,
            _ => {}
        }
        Ok(R(Box::new(a)))
    }

    pub(in crate::real) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        match self {
            Value::Scalar(s) => s.signs(line, m),
            Value::Log(x) => x.signs(m),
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
        if matches!(self, Value::Log(_)) || matches!(r, Value::Log(_)) {
            return super::logarithm::Log::compare(self, r, line, m);
        }
        if let (Value::Scalar(a), Value::Scalar(b)) = (self, r) {
            return a.compare(b, line, m);
        }
        let mut a = self.extended(line, m)?;
        let b = r.extended(line, m)?;
        m.pay(line.len(), line.len().saturating_mul(16))?;
        let mut out = a
            .scale
            .iter()
            .zip(&b.scale)
            .map(|(&l, &r)| OrderingCell {
                left: l != 0,
                right: r != 0,
                difference: 0,
            })
            .collect::<Vec<_>>();
        if out.iter().any(|c| c.left && c.right) {
            a.binary(Op::Subtract, b, line, m)?;
            for (cell, diff) in out.iter_mut().zip(a.signed(line, m)?) {
                cell.difference = diff;
            }
        }
        Ok(out)
    }
}
