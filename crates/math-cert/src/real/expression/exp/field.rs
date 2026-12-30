//! Replay only the value of a proposed quadratic coefficient or base.
//! Field discovery, denesting and choice of generator belong to the producer.
use super::super::super::{QuadraticHint, arithmetic::rational};
use super::super::{CertError, Meter, Op, Q, Result, SignDomain, Value};
use super::alg::{alg_add_const, alg_binary, alg_defined_mask};
use super::surd_base::QuadBase;

#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::real) struct Candidate {
    value: QuadBase,
    power: Option<(i64, u32)>,
}

impl Candidate {
    pub(in crate::real) fn read(xs: &[QuadraticHint], m: &mut Meter<'_>) -> Result<Vec<Self>> {
        if xs.len() > 32 {
            return Err(CertError::BudgetExceeded("quadratic_candidates"));
        }
        m.pay(8 * xs.len(), size_of_val(xs) + xs.len() * size_of::<Self>())?;
        let mut out = Vec::with_capacity(xs.len());
        for x in xs {
            let a = rational(&x.a, m)?;
            let b = rational(&x.b, m)?;
            let d = x.d;
            // A nonsquare makes the two coordinates unique and ensures that
            // every nonzero field element has nonzero norm.
            let field = !b.is_zero() && (2..=10_000).contains(&d) && d.isqrt().pow(2) != d;
            let valid = match x.power {
                None => field,
                Some((1, 2 | 4)) if b.is_zero() => d == 1 && a.sign_i8() > 0 && a != Q::one(),
                Some((p, q)) => {
                    field
                        && !a.is_zero()
                        && matches!((p.unsigned_abs(), q), (1, 1 | 2 | 4) | (2 | 4, 1))
                        && QuadBase::sign_q(&a.checked_sub(&Q::one(), m.bits())?, &b, d, m.bits())?
                            > 0
                }
            };
            let item = Self {
                value: QuadBase { a, b, d },
                power: x.power,
            };
            if !valid || out.last().is_some_and(|prev| prev >= &item) {
                return Err(CertError::NonCanonicalWitness);
            }
            out.push(item);
        }
        Ok(out)
    }

    fn matches(&self, x: &Value, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<bool> {
        let (p, q) = self.power.unwrap_or((1, 1));
        let (a, b) = self.value.pow_int(p, m)?;
        let mut power = None;
        for _ in 0..q.trailing_zeros() {
            let y = power.as_ref().unwrap_or(x);
            power = Some(alg_binary(Op::Multiply, y, y, line, m)?);
        }
        // x^q - a = b sqrt(d) iff both squares and signs agree. Every
        // sign must exist, including at the boundary of each open cell.
        let z = alg_add_const(power.as_ref().unwrap_or(x), &a.neg(), line, m)?;
        if !uniform(&z, b.sign_i8(), line, m)? {
            return Ok(false);
        }
        if b.is_zero() {
            return Ok(true);
        }
        let square = alg_binary(Op::Multiply, &z, &z, line, m)?;
        let bits = m.bits();
        let k = b
            .checked_mul(&b, bits)?
            .checked_mul(&Q::from_pair(self.value.d, 1, bits)?, bits)?;
        uniform(&alg_add_const(&square, &k.neg(), line, m)?, 0, line, m)
    }
}

fn uniform(v: &Value, sign: i8, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<bool> {
    let signs = v.signs(line, m)?;
    Ok(signs.len() == line.len() && signs.iter().all(|s| *s == Some(sign)))
}

fn find<'a>(
    v: &Value,
    base: bool,
    line: &'a dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<&'a Candidate>> {
    if line.quadratics().is_empty() || line.len() == 0 {
        return Ok(None);
    }
    // Skip nonconstant inputs without requesting sign cuts for trial values.
    let constant = match v {
        Value::Scalar(s) => s.form.den == 2 && s.p.len() <= 1 && s.q.len() == 1,
        Value::SameBase(s) => s.index == 2 && s.base_num.len() == 1 && s.base_den.len() == 1,
        Value::Radical(r) => {
            r.p.iter()
                .chain(&r.q)
                .chain(
                    r.levels
                        .iter()
                        .flat_map(|l| l.square.iter().chain(&l.scale)),
                )
                .all(|p| p.len() <= 1)
        }
        _ => false,
    };
    if !constant
        || (base && !uniform(v, 1, line, m)?)
        || (!base && alg_defined_mask(v, line, m)?.contains(&false))
    {
        return Ok(None);
    }
    for candidate in line.quadratics() {
        m.pay(1, 0)?;
        if candidate.power.is_some() == base && candidate.matches(v, line, m)? {
            return Ok(Some(candidate));
        }
    }
    Ok(None)
}

pub(in crate::real::expression) fn extract_const_in_field(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, Q, i64)>> {
    Ok(find(v, false, line, m)?.map(|c| (c.value.a.clone(), c.value.b.clone(), c.value.d)))
}

pub(in crate::real::expression) enum BaseExtract {
    Surd(QuadBase, i64, u32),
    RatRoot(Q, u32),
}

pub(in crate::real::expression) fn extract_base(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<BaseExtract>> {
    let Some(c) = find(v, true, line, m)? else {
        return Ok(None);
    };
    let Some((p, q)) = c.power else {
        return Ok(None);
    };
    Ok(Some(if c.value.b.is_zero() {
        BaseExtract::RatRoot(c.value.a.clone(), q)
    } else {
        BaseExtract::Surd(c.value.clone(), p, q)
    }))
}
