//! Independent multiplicative container for mixed signed factors in `math-cert`.
use super::super::{CertError, Meter, Op, OrderingCell, Q, Result, SignDomain, Value};
use super::alg::{copy_alg, intersect_valid, is_algebraic, strict_const, value_defined};

pub(super) const MAX_FACTORED_LEN: usize = 64;

#[derive(Debug)]
pub(in crate::real) struct Factored {
    pub(in crate::real::expression) sign: i8,
    pub(in crate::real::expression) num: Vec<(Value, bool)>,
    pub(in crate::real::expression) den: Vec<(Value, bool)>,
    pub(in crate::real::expression) guards: Vec<Value>,
    pub(in crate::real::expression) valid: Vec<bool>,
    pub(in crate::real::expression) exact: bool,
}

fn copy_factor(v: &Value, m: &mut Meter<'_>) -> Result<Value> {
    match v {
        _ if is_algebraic(v) => copy_alg(v, m),
        Value::Exp(e) => Ok(Value::Exp(Box::new(e.duplicate(m)?))),
        Value::SurdExp(s) => Ok(Value::SurdExp(Box::new(s.duplicate(m)?))),
        Value::VarExp(v) => Ok(Value::VarExp(Box::new(v.duplicate(m)?))),
        Value::Log(l) => Ok(Value::Log(Box::new(l.duplicate(m)?))),
        Value::LinCombo(lc) => Ok(Value::LinCombo(Box::new(lc.duplicate(m)?))),
        Value::TransRad(tr) => Ok(Value::TransRad(Box::new(tr.duplicate(m)?))),
        _ => Err(CertError::UnsupportedOperator),
    }
}

impl Factored {
    pub(in crate::real::expression) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        m.pay(self.valid.len(), size_of::<Self>() + self.valid.len())?;
        let copy_pairs = |xs: &[(Value, bool)], m: &mut Meter<'_>| -> Result<Vec<(Value, bool)>> {
            xs.iter()
                .map(|(x, even)| Ok((copy_factor(x, m)?, *even)))
                .collect()
        };
        let copy_list = |xs: &[Value], m: &mut Meter<'_>| -> Result<Vec<Value>> {
            xs.iter().map(|x| copy_factor(x, m)).collect()
        };
        Ok(Self {
            sign: self.sign,
            num: copy_pairs(&self.num, m)?,
            den: copy_pairs(&self.den, m)?,
            guards: copy_list(&self.guards, m)?,
            valid: self.valid.clone(),
            exact: self.exact,
        })
    }

    pub(super) fn from_value(v: &Value, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Self> {
        if let Value::Factored(f) = v {
            return f.duplicate(m);
        }
        if let Some(c) = strict_const(v, m)? {
            let neg1 = Q::from_pair(-1, 1, m.bits())?;
            let (sign, num) = if c.is_zero() {
                (0, Vec::new())
            } else if c == Q::one() {
                (1, Vec::new())
            } else if c == neg1 {
                (-1, Vec::new())
            } else {
                (1, vec![(copy_factor(v, m)?, false)])
            };
            return Ok(Self {
                sign,
                num,
                den: Vec::new(),
                guards: Vec::new(),
                valid: vec![true; line.len()],
                exact: true,
            });
        }
        Ok(Self {
            sign: 1,
            num: vec![(copy_factor(v, m)?, false)],
            den: Vec::new(),
            guards: Vec::new(),
            valid: vec![true; line.len()],
            exact: !matches!(
                v,
                Value::Log(l) if matches!(l.as_ref(), super::super::logarithm::Log::Prod(_))
            ),
        })
    }

    pub(in crate::real::expression) fn combine(
        op: Op,
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let mut a = Self::from_value(lhs, line, m)?;
        let mut d = Self::from_value(rhs, line, m)?;
        let div = op == Op::Divide;
        if div && d.sign == 0 {
            a.valid.fill(false);
            a.exact = false;
            return Ok(a);
        }
        if div {
            for (g, _) in &d.den {
                a.guards.push(copy_factor(g, m)?);
            }
            std::mem::swap(&mut d.num, &mut d.den);
        }
        a.valid = intersect_valid(&a.valid, &d.valid, m)?;
        a.sign *= d.sign;
        a.exact &= d.exact;
        a.num.extend(d.num);
        a.den.extend(d.den);
        a.guards.extend(d.guards);
        if a.num.len() + a.den.len() + a.guards.len() > MAX_FACTORED_LEN {
            return Err(CertError::UnsupportedOperator);
        }
        Ok(a)
    }

    // Compute a signed numerator over the original D. Never multiply
    // the comparison by D without checking the sign of D on its cell.
    fn quotient_sum(
        op: Op,
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        use super::LinCombo;
        let simple = |v: &Value| is_algebraic(v) || matches!(v, Value::Exp(e) if e.is_monomial());
        let (q, other, first) = if simple(rhs) {
            (lhs, rhs, true)
        } else if simple(lhs) {
            (rhs, lhs, false)
        } else {
            return Ok(None);
        };
        let (num, expanded, mask);
        let (source, den, sign, valid) = match q {
            Value::Factored(f) if f.exact && f.guards.is_empty() => {
                let [(d @ (Value::LinCombo(_) | Value::Exp(_)), false)] = f.den.as_slice() else {
                    return Ok(None);
                };
                let n = match f.num.as_slice() {
                    [] => {
                        num = super::alg::const_alg(Q::one(), line);
                        &num
                    }
                    [(n, false)] => n,
                    _ => return Ok(None),
                };
                (n, d, f.sign, &f.valid)
            }
            Value::Exp(e) if e.den.len() > 1 => {
                // Resolve the original guards before separating the ratio polynomial.
                mask = e.defined_mask(line, m)?;
                let mut n = e.duplicate(m)?;
                let mut d = super::Exp::constant_like(Q::one(), e, line, m)?;
                n.guards.clear();
                std::mem::swap(&mut d.num, &mut n.den);
                num = Value::Exp(Box::new(n));
                expanded = Value::Exp(Box::new(d));
                (&num, &expanded, 1, &mask)
            }
            _ => return Ok(None),
        };
        let Some(d) = LinCombo::from_value(den, line, m)? else {
            return Ok(None);
        };
        let den = &Value::LinCombo(Box::new(d));
        let Some(mut n) = LinCombo::from_value(source, line, m)? else {
            return Ok(None);
        };
        // Clearing terms leaves their validity mask in place.
        match sign {
            -1 => n = n.negate(line, m)?,
            0 => n.terms.clear(),
            1 => {}
            _ => return Err(CertError::UnsupportedOperator),
        }
        let n = Value::LinCombo(Box::new(n));
        let cd = LinCombo::combine(Op::Multiply, den, other, line, m)?;
        let (a, b) = if first { (&n, &cd) } else { (&cd, &n) };
        let numerator = LinCombo::combine(op, a, b, line, m)?;
        let mut out = Self::combine(Op::Divide, &numerator, den, line, m)?;
        out.valid = intersect_valid(&out.valid, valid, m)?;
        Ok(Some(out))
    }

    pub(super) fn try_add_sub(
        op: Op,
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        if let Some(result) = Self::quotient_sum(op, lhs, rhs, line, m)? {
            return Ok(Some(result));
        }
        super::factored_add::try_add_sub(op, lhs, rhs, line, m)
    }

    pub(in crate::real) fn negate(mut self) -> Self {
        self.sign = -self.sign;
        self
    }

    pub(super) fn int_power(mut self, k: i64, m: &mut Meter<'_>) -> Result<Self> {
        if k != 1 {
            self.exact = false;
        }
        if k == 0 {
            if self.sign == 0 {
                self.valid.fill(false);
                return Ok(self);
            }
            self.guards.extend(self.num.drain(..).map(|(x, _)| x));
            self.guards.extend(self.den.drain(..).map(|(x, _)| x));
            self.sign = 1;
            return Ok(self);
        }
        if k < 0 {
            if self.sign == 0 {
                self.valid.fill(false);
                return Ok(self);
            }
            for (g, _) in &self.den {
                self.guards.push(copy_factor(g, m)?);
            }
            std::mem::swap(&mut self.num, &mut self.den);
        }
        if k % 2 == 0 {
            self.sign = self.sign.abs();
            for (_, even) in &mut self.num {
                *even = true;
            }
            for (_, even) in &mut self.den {
                *even = true;
            }
        }
        Ok(self)
    }

    pub(in crate::real) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let mut valid = self.valid.clone();
        let mut acc = vec![self.sign; line.len()];
        for g in &self.guards {
            let gs = g.signs(line, m)?;
            for (v, s) in valid.iter_mut().zip(gs) {
                *v &= matches!(s, Some(x) if x != 0);
            }
        }
        for (d, even) in &self.den {
            let ds = d.signs(line, m)?;
            for ((v, a), s) in valid.iter_mut().zip(&mut acc).zip(ds) {
                match s {
                    Some(x) if x != 0 => *a *= if *even { x.abs() } else { x },
                    _ => *v = false,
                }
            }
        }
        for (n, even) in &self.num {
            let ns = n.signs(line, m)?;
            for ((v, a), s) in valid.iter_mut().zip(&mut acc).zip(ns) {
                match s {
                    Some(x) => *a *= if *even { x.abs() } else { x },
                    None => *v = false,
                }
            }
        }
        Ok(valid
            .into_iter()
            .zip(acc)
            .map(|(ok, s)| ok.then_some(s))
            .collect())
    }

    pub(in crate::real) fn defined_mask(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<bool>> {
        let mut valid = self.valid.clone();
        for g in &self.guards {
            let gs = g.signs(line, m)?;
            for (v, s) in valid.iter_mut().zip(gs) {
                *v &= matches!(s, Some(x) if x != 0);
            }
        }
        for (d, _) in &self.den {
            let ds = d.signs(line, m)?;
            for (v, s) in valid.iter_mut().zip(ds) {
                *v &= matches!(s, Some(x) if x != 0);
            }
        }
        for (n, _) in &self.num {
            let nd = value_defined(n, line, m)?;
            for (v, ok) in valid.iter_mut().zip(nd) {
                *v &= ok;
            }
        }
        Ok(valid)
    }

    pub(in crate::real::expression) fn compare_values(
        a: &Value,
        b: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let is_zero = |v: &Value, m: &mut Meter<'_>| -> Result<bool> {
            Ok(strict_const(v, m)?.is_some_and(|q| q == Q::zero()))
        };
        let (f, flip) = if let Value::Factored(f) = a
            && is_zero(b, m)?
        {
            (f, false)
        } else if let Value::Factored(f) = b
            && is_zero(a, m)?
        {
            (f, true)
        } else if let Some(diff) = match Self::try_add_sub(Op::Subtract, a, b, line, m)? {
            Some(f) => Some(Value::Factored(Box::new(f))),
            None => super::super::logarithm::try_log_quotient_sum(Op::Subtract, a, b, line, m)?,
        } {
            return a.compare_difference(b, &diff.signs(line, m)?, line, m);
        } else {
            return super::LinCombo::compare_values(a, b, line, m);
        };
        let signs = f.signs(line, m)?;
        m.pay(line.len(), line.len().saturating_mul(8))?;
        Ok(signs
            .into_iter()
            .map(|s| match s {
                Some(x) => OrderingCell {
                    left: true,
                    right: true,
                    difference: if flip { -x } else { x },
                },
                None => OrderingCell {
                    left: flip,
                    right: !flip,
                    difference: 0,
                },
            })
            .collect())
    }
}

impl super::Exp {
    pub(in crate::real::expression) fn compare_values(
        a: &Value,
        b: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        if matches!(a, Value::Factored(_)) || matches!(b, Value::Factored(_)) {
            return Factored::compare_values(a, b, line, m);
        }
        let diff = Self::combine(Op::Subtract, a, b, line, m)?;
        a.compare_difference(b, &diff.signs(line, m)?, line, m)
    }
}
