//! Checked `Abs`, `Sqrt`, and dyadic powers over `LogRat` and `Exp` in `math-cert`,
//! reusing `Radical` + `tower.rs` via `TransDomain: SignDomain`.
use super::exp::Exp;
use super::exp::alg::{alg_binary, alg_constant_value, alg_scale, const_alg, copy_alg};
use super::exp::poly::{eval_exp_poly, primitive_base};
use super::logarithm::{LogBase, LogRat};
use super::radical::Radical;
use super::{CertError, Meter, Op, Q, Result, Scalar, SignDomain, Value};

#[derive(Debug)]
pub(in crate::real) enum TransCoord {
    Log {
        base: LogBase,
        arg_num: Box<Value>,
        arg_den: Box<Value>,
    },
    Exp {
        scale_base: Q,
        scale_exp: Box<Value>,
        ratio_base: Q,
        ratio_exp: Box<Value>,
    },
}

pub(super) fn same_value(
    a: &Value,
    b: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<bool> {
    let Ok(diff) = alg_binary(Op::Subtract, a, b, line, m) else {
        return Ok(false);
    };
    Ok(alg_constant_value(&diff, line, m)?.is_some_and(|c| c.is_zero()))
}

pub(super) fn canonical_scale(
    base: Q,
    exp: Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<(Q, Value)> {
    if base == Q::one() || alg_constant_value(&exp, line, m)?.is_some_and(|c| c.is_zero()) {
        return Ok((Q::one(), const_alg(Q::zero(), line)));
    }
    if let Some((r, k)) = primitive_base(&base, m)?
        && (r != base || k != 1)
    {
        let kq = Q::from_pair(k, 1, m.bits())?;
        return Ok((r, alg_scale(&exp, &kq, line, m)?));
    }
    Ok((base, exp))
}

impl TransCoord {
    pub(super) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        match self {
            Self::Log {
                base,
                arg_num,
                arg_den,
            } => Ok(Self::Log {
                base: base.duplicate(m)?,
                arg_num: Box::new(copy_alg(arg_num, m)?),
                arg_den: Box::new(copy_alg(arg_den, m)?),
            }),
            Self::Exp {
                scale_base,
                scale_exp,
                ratio_base,
                ratio_exp,
            } => Ok(Self::Exp {
                scale_base: scale_base.clone(),
                scale_exp: Box::new(copy_alg(scale_exp, m)?),
                ratio_base: ratio_base.clone(),
                ratio_exp: Box::new(copy_alg(ratio_exp, m)?),
            }),
        }
    }

    pub(super) fn same(
        &self,
        other: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<bool> {
        match (self, other) {
            (
                Self::Log {
                    base: b1,
                    arg_num: n1,
                    arg_den: d1,
                },
                Self::Log {
                    base: b2,
                    arg_num: n2,
                    arg_den: d2,
                },
            ) => Ok(b1.same(b2, line, m)?
                && same_value(n1, n2, line, m)?
                && same_value(d1, d2, line, m)?),
            (
                Self::Exp {
                    scale_base: sb1,
                    scale_exp: se1,
                    ratio_base: rb1,
                    ratio_exp: re1,
                },
                Self::Exp {
                    scale_base: sb2,
                    scale_exp: se2,
                    ratio_base: rb2,
                    ratio_exp: re2,
                },
            ) => Ok(sb1 == sb2
                && rb1 == rb2
                && same_value(se1, se2, line, m)?
                && same_value(re1, re2, line, m)?),
            _ => Ok(false),
        }
    }
}

pub(super) struct TransDomain<'a> {
    pub(super) coord: &'a TransCoord,
    pub(super) valid: &'a [bool],
    pub(super) line: &'a dyn SignDomain,
}

impl SignDomain for TransDomain<'_> {
    fn levels(&self) -> &[Q] {
        self.line.levels()
    }
    fn power_relations(&self) -> &[(i64, i64, u32)] {
        self.line.power_relations()
    }
    fn quadratics(&self) -> &[super::Candidate] {
        self.line.quadratics()
    }
    fn scales(&self) -> &[Q] {
        self.line.scales()
    }
    fn power_images(&self) -> Option<&super::Images> {
        self.line.power_images()
    }
    fn len(&self) -> usize {
        self.line.len()
    }

    fn signs(&self, p: &[Q], m: &mut Meter<'_>) -> Result<Vec<i8>> {
        m.pay(self.line.len(), self.line.len())?;
        if p.is_empty() {
            return Ok(vec![0; self.line.len()]);
        }
        if p.len() == 1 {
            let s = p[0].sign_i8();
            return Ok(self
                .valid
                .iter()
                .map(|&ok| if ok { s } else { 0 })
                .collect());
        }
        let raw = match self.coord {
            TransCoord::Log {
                base,
                arg_num,
                arg_den,
            } => LogRat::eval_poly_on(base, arg_num, arg_den, p, self.line, m)?,
            TransCoord::Exp {
                ratio_base,
                ratio_exp,
                ..
            } => {
                if *ratio_base == Q::one() {
                    let mut sum = Q::zero();
                    for c in p {
                        sum = sum.checked_add(c, m.bits())?;
                    }
                    let s = sum.sign_i8();
                    return Ok(self
                        .valid
                        .iter()
                        .map(|&ok| if ok { s } else { 0 })
                        .collect());
                }
                eval_exp_poly(p, ratio_base, ratio_exp, self.line, m)?
            }
        };
        self.valid
            .iter()
            .zip(raw)
            .map(|(&ok, s)| {
                if !ok {
                    Ok(0)
                } else {
                    s.ok_or(CertError::CompletenessUnproved)
                }
            })
            .collect()
    }

    fn compare_rational_at(
        &self,
        _index: usize,
        _num: &[Q],
        _den: &[Q],
        _den_sign: i8,
        _value: &Q,
        _m: &mut Meter<'_>,
    ) -> Result<i8> {
        Err(CertError::UnsupportedOperator)
    }
}

#[derive(Debug)]
pub(in crate::real) struct TransRad {
    pub(super) coord: TransCoord,
    pub(in crate::real::expression) valid: Vec<bool>,
    pub(super) rad: Radical,
}

impl TransRad {
    pub(in crate::real::expression) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        m.pay(self.valid.len(), size_of::<Self>() + self.valid.len())?;
        Ok(Self {
            coord: self.coord.duplicate(m)?,
            valid: self.valid.clone(),
            rad: self.rad.duplicate(m)?,
        })
    }

    pub(super) fn sync_valid(&mut self) {
        for (v, &s) in self.valid.iter_mut().zip(&self.rad.scale) {
            *v &= s != 0;
        }
        self.rad.mask_all(&self.valid);
    }

    pub(in crate::real::expression) fn apply_mask(&mut self, mask: &[bool]) {
        for (v, &ok) in self.valid.iter_mut().zip(mask) {
            *v &= ok;
        }
        self.rad.mask_all(&self.valid);
    }

    pub(super) fn from_plain_on(
        coord: TransCoord,
        num: Vec<Q>,
        den: Vec<Q>,
        valid: Vec<bool>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let td = TransDomain {
            coord: &coord,
            valid: &valid,
            line,
        };
        let sc = Scalar::checked(num, den, valid.clone());
        let rad = Radical::from_scalar(&sc, &td, m)?;
        let mut out = Self { coord, valid, rad };
        out.sync_valid();
        Ok(out)
    }

    pub(in crate::real::expression) fn from_log_unary(
        lr: &LogRat,
        abs: bool,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let valid = lr.defined_mask(line, m)?;
        let coord = TransCoord::Log {
            base: lr.base.duplicate(m)?,
            arg_num: Box::new(copy_alg(&lr.arg_num, m)?),
            arg_den: Box::new(copy_alg(&lr.arg_den, m)?),
        };
        let mut out = Self::from_plain_on(coord, lr.num.clone(), lr.den.clone(), valid, line, m)?;
        let td = TransDomain {
            coord: &out.coord,
            valid: &out.valid,
            line,
        };
        out.rad.attach_with_mode(abs, abs, &td, m)?;
        out.sync_valid();
        Ok(out)
    }

    pub(in crate::real::expression) fn from_log_power(
        lr: &LogRat,
        p: i64,
        q: u32,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let valid = lr.defined_mask(line, m)?;
        let coord = TransCoord::Log {
            base: lr.base.duplicate(m)?,
            arg_num: Box::new(copy_alg(&lr.arg_num, m)?),
            arg_den: Box::new(copy_alg(&lr.arg_den, m)?),
        };
        Self::from_plain_on(coord, lr.num.clone(), lr.den.clone(), valid, line, m)?
            .power(p, q, line, m)
    }

    pub(in crate::real::expression) fn from_exp_unary(
        e: &Exp,
        abs: bool,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let valid = e.defined_mask(line, m)?;
        let raw_exp = if abs || e.scale_base == Q::one() {
            copy_alg(&e.scale_exp, m)?
        } else {
            let half = Q::from_pair(1, 2, m.bits())?;
            alg_scale(&e.scale_exp, &half, line, m)?
        };
        let (scale_base, scale_exp) = canonical_scale(e.scale_base.clone(), raw_exp, line, m)?;
        let coord = TransCoord::Exp {
            scale_base,
            scale_exp: Box::new(scale_exp),
            ratio_base: e.ratio_base.clone(),
            ratio_exp: Box::new(copy_alg(&e.ratio_exp, m)?),
        };
        let mut out = Self::from_plain_on(coord, e.num.clone(), e.den.clone(), valid, line, m)?;
        let td = TransDomain {
            coord: &out.coord,
            valid: &out.valid,
            line,
        };
        out.rad.attach_with_mode(abs, abs, &td, m)?;
        out.sync_valid();
        Ok(out)
    }

    pub(in crate::real::expression) fn unary(
        &self,
        op: Op,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let mut out = self.duplicate(m)?;
        match op {
            Op::Negate => {
                out.rad.negate(m)?;
                Ok(out)
            }
            Op::Abs | Op::Sqrt => {
                if op == Op::Sqrt {
                    out.scale_exp_by(1, 2, line, m)?;
                }
                let td = TransDomain {
                    coord: &out.coord,
                    valid: &out.valid,
                    line,
                };
                out.rad
                    .attach_with_mode(op == Op::Abs, op == Op::Abs, &td, m)?;
                out.sync_valid();
                Ok(out)
            }
            _ => Err(CertError::UnsupportedOperator),
        }
    }

    pub(in crate::real::expression) fn power(
        &self,
        p: i64,
        q: u32,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        if !q.is_power_of_two() || q > 4 || p.unsigned_abs() > 8 {
            return Err(CertError::UnsupportedOperator);
        }
        let mut out = self.duplicate(m)?;
        let td = TransDomain {
            coord: &out.coord,
            valid: &out.valid,
            line,
        };
        out.rad.raise(p, q, &td, m)?;
        out.sync_valid();
        out.scale_exp_by(p, i64::from(q), line, m)?;
        Ok(out)
    }

    fn scale_exp_by(
        &mut self,
        p: i64,
        q: i64,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        if let TransCoord::Exp {
            scale_base,
            scale_exp,
            ..
        } = &mut self.coord
            && *scale_base != Q::one()
        {
            if p == 0 {
                *scale_base = Q::one();
                **scale_exp = const_alg(Q::zero(), line);
                return Ok(());
            }
            let ratio = Q::from_pair(p, q, m.bits())?;
            let ne = alg_scale(scale_exp, &ratio, line, m)?;
            let (nb, nse) = canonical_scale(scale_base.clone(), ne, line, m)?;
            *scale_base = nb;
            **scale_exp = nse;
        }
        Ok(())
    }

    pub(in crate::real) fn defined_mask(&self, m: &mut Meter<'_>) -> Result<Vec<bool>> {
        m.pay(self.valid.len(), self.valid.len())?;
        Ok(self.valid.clone())
    }

    pub(in crate::real) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        if !self.valid.iter().any(|&ok| ok) {
            return Ok(vec![None; line.len()]);
        }
        let td = TransDomain {
            coord: &self.coord,
            valid: &self.valid,
            line,
        };
        let raw = self.rad.signed(&td, m)?;
        Ok(self
            .valid
            .iter()
            .zip(raw)
            .map(|(&ok, s)| ok.then_some(s))
            .collect())
    }
}

pub(in crate::real::expression) fn try_arithmetic(
    op: Op,
    args: &[&Value],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    use super::exp::alg::plain_const_with_mask;
    use super::logarithm::Log;
    let out = match (op, args) {
        (Op::Negate | Op::Abs | Op::Sqrt, [Value::TransRad(tr)]) => {
            Value::TransRad(Box::new(tr.unary(op, line, m)?))
        }
        (Op::Power, [Value::TransRad(tr), n]) => {
            let (c, n_mask) =
                plain_const_with_mask(n, line, m)?.ok_or(CertError::UnsupportedOperator)?;
            let (p, q) = c.exponent()?;
            let mut out = tr.power(p, q, line, m)?;
            out.apply_mask(&n_mask);
            Value::TransRad(Box::new(out))
        }
        (Op::Abs | Op::Sqrt, [Value::Log(l)]) => {
            let Log::Rat(lr) = l.as_ref() else {
                return Err(CertError::UnsupportedOperator);
            };
            Value::TransRad(Box::new(TransRad::from_log_unary(
                lr,
                op == Op::Abs,
                line,
                m,
            )?))
        }
        (Op::Abs, [Value::Exp(e)]) => {
            Value::TransRad(Box::new(TransRad::from_exp_unary(e, true, line, m)?))
        }
        (Op::Sqrt, [Value::Exp(e)]) if !e.is_monomial() => {
            Value::TransRad(Box::new(TransRad::from_exp_unary(e, false, line, m)?))
        }
        (Op::Add | Op::Subtract | Op::Multiply | Op::Divide, [x, y])
            if matches!(x, Value::TransRad(_)) || matches!(y, Value::TransRad(_)) =>
        {
            TransRad::combine(op, x, y, line, m)?
        }
        _ => return Ok(None),
    };
    Ok(Some(out))
}
