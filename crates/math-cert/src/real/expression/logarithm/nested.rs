//! Independent replay for nested real logarithms `scale * log_B(inner)` (and `|...|`).
use super::super::{CertError, Meter, Op, OrderingCell, Q, Result, SignDomain, Value};
use super::align::{copy_algebraic, factor_signs, plain_constant_raw, ratio, value_valid_mask};
use super::{Log, LogKind};

const MAX_NEST_DEPTH: u8 = 8;

#[derive(Debug)]
pub(super) struct NestedLog {
    pub(super) scale: Q,
    pub(super) outer_base: Option<Value>,
    pub(super) inner: Box<Log>,
    pub(super) abs: bool,
    pub(super) depth: u8,
    pub(super) signs: Vec<Option<i8>>,
}

fn rational_power(base: &Q, exp: &Q, m: &mut Meter<'_>) -> Result<Option<Q>> {
    if base.sign_i8() != 1 {
        return Ok(None);
    }
    if exp.is_zero() {
        return Ok(Some(Q::one()));
    }
    let (p, q) = exp.exponent()?;
    let root = if q == 1 {
        base.clone()
    } else {
        let Some(r) = base.root_magnitude(q) else {
            return Ok(None);
        };
        r
    };
    Ok(Some(root.checked_pow_i64(p, m.bits())?))
}

impl NestedLog {
    pub(super) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        m.pay(self.signs.len(), size_of::<Self>() + self.signs.len())?;
        Ok(Self {
            scale: self.scale.clone(),
            outer_base: self
                .outer_base
                .as_ref()
                .map(|x| copy_algebraic(x, m))
                .transpose()?,
            inner: Box::new(self.inner.duplicate(m)?),
            abs: self.abs,
            depth: self.depth,
            signs: self.signs.clone(),
        })
    }

    pub(super) fn restrict_valid(&mut self, mask: &[bool]) {
        for (slot, &ok) in self.signs.iter_mut().zip(mask) {
            if !ok {
                *slot = None;
            }
        }
    }

    pub(super) fn wrap(
        inner: &Log,
        outer_base: Option<&Value>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let depth = inner.depth().saturating_add(1);
        if depth > MAX_NEST_DEPTH {
            return Err(CertError::UnsupportedOperator);
        }
        let inner_copy = inner.duplicate(m)?;
        let inner_s = inner_copy.signs(line, m)?;
        let inner_vs_one = inner_copy.compare_with_rat(&Q::one(), line, m)?;
        let base_copy = outer_base.map(|b| copy_algebraic(b, m)).transpose()?;
        let base_s = base_copy
            .as_ref()
            .map(|b| factor_signs(b, line, m))
            .transpose()?;
        m.pay(line.len(), line.len().saturating_mul(4))?;
        let mut signs = Vec::with_capacity(line.len());
        for i in 0..line.len() {
            let valid_inner = inner_s[i] == Some(1);
            let b_dir = match &base_s {
                None => Some(1i8),
                Some(v) => v[i].filter(|&x| x != 0),
            };
            let cell = if valid_inner {
                b_dir.zip(inner_vs_one[i]).map(|(bd, d)| bd * d)
            } else {
                None
            };
            signs.push(cell);
        }
        Ok(Self {
            scale: Q::one(),
            outer_base: base_copy,
            inner: Box::new(inner_copy),
            abs: false,
            depth,
            signs,
        })
    }

    pub(super) fn try_scale(
        op: Op,
        l: &Value,
        r: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        match (op, l, r) {
            (Op::Multiply, Value::Log(x), c) | (Op::Multiply, c, Value::Log(x)) => {
                let LogKind::Nested(n) = &x.0 else {
                    return Ok(None);
                };
                let Some(cv) = plain_constant_raw(c, m)? else {
                    return Ok(None);
                };
                let mask = value_valid_mask(c, line, m)?;
                let mut out = n.duplicate(m)?;
                out.scale = out.scale.checked_mul(&cv, m.bits())?;
                let cs = cv.sign_i8();
                for (slot, ok) in out.signs.iter_mut().zip(mask) {
                    *slot = if ok { slot.map(|s| s * cs) } else { None };
                }
                Ok(Some(out))
            }
            (Op::Divide, Value::Log(x), c) => {
                let LogKind::Nested(n) = &x.0 else {
                    return Ok(None);
                };
                let Some(cv) = plain_constant_raw(c, m)? else {
                    return Ok(None);
                };
                if cv.is_zero() {
                    return Err(CertError::UnsupportedOperator);
                }
                let mask = value_valid_mask(c, line, m)?;
                let mut out = n.duplicate(m)?;
                out.scale = out.scale.checked_div(&cv, m.bits())?;
                let cs = cv.sign_i8();
                for (slot, ok) in out.signs.iter_mut().zip(mask) {
                    *slot = if ok { slot.map(|s| s * cs) } else { None };
                }
                Ok(Some(out))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn compare_with_rat(
        &self,
        level: &Q,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        if self.scale.is_zero() {
            let d = level.neg().sign_i8();
            return Ok(self.signs.iter().map(|s| s.map(|_| d)).collect());
        }
        if self.abs {
            if level.sign_i8() < 0 {
                return Ok(self.signs.iter().map(|s| s.map(|_| 1)).collect());
            }
            if level.is_zero() {
                return Ok(self.signs.iter().map(|s| s.map(i8::abs)).collect());
            }
            let pos = self.signed_minus_level(level, line, m)?;
            let neg = self.signed_minus_level(&level.neg(), line, m)?;
            return Ok(pos
                .into_iter()
                .zip(neg)
                .map(|(a, b)| a.zip(b).map(|(x, y)| x * y))
                .collect());
        }
        self.signed_minus_level(level, line, m)
    }

    fn signed_minus_level(
        &self,
        level: &Q,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let target = level.checked_div(&self.scale, m.bits())?;
        let scale_dir = self.scale.sign_i8();
        let inner_level = if target.is_zero() {
            Q::one()
        } else {
            let Some(base) = &self.outer_base else {
                return Err(CertError::UnsupportedOperator);
            };
            let Some(bv) = plain_constant_raw(base, m)? else {
                return Err(CertError::UnsupportedOperator);
            };
            let Some(val) = rational_power(&bv, &target, m)? else {
                return Err(CertError::UnsupportedOperator);
            };
            val
        };
        let inner_cmp = self.inner.compare_with_rat(&inner_level, line, m)?;
        let base_s = self
            .outer_base
            .as_ref()
            .map(|b| factor_signs(b, line, m))
            .transpose()?;
        m.pay(line.len(), line.len().saturating_mul(4))?;
        Ok((0..line.len())
            .map(|i| {
                self.signs[i]?;
                let bd = match &base_s {
                    None => 1i8,
                    Some(v) => v[i].filter(|&x| x != 0)?,
                };
                inner_cmp[i].map(|d| scale_dir * bd * d)
            })
            .collect())
    }

    pub(super) fn compare(
        l: &Value,
        r: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        match (l, r) {
            (Value::Log(x), other) if matches!(x.0, LogKind::Nested(_)) => {
                let LogKind::Nested(nl) = &x.0 else {
                    return Err(CertError::UnsupportedOperator);
                };
                if let Some(c) = plain_constant_raw(other, m)? {
                    let r_ok = value_valid_mask(other, line, m)?;
                    let diffs = nl.compare_with_rat(&c, line, m)?;
                    return zip_nested_const(&nl.signs, &r_ok, &diffs, false, m);
                }
                if let Value::Log(y) = other
                    && let LogKind::Nested(nr) = &y.0
                {
                    return compare_nested_pair(nl, nr, line, m);
                }
                Err(CertError::UnsupportedOperator)
            }
            (other, Value::Log(y)) if matches!(y.0, LogKind::Nested(_)) => {
                let LogKind::Nested(nr) = &y.0 else {
                    return Err(CertError::UnsupportedOperator);
                };
                if let Some(c) = plain_constant_raw(other, m)? {
                    let l_ok = value_valid_mask(other, line, m)?;
                    let diffs = nr.compare_with_rat(&c, line, m)?;
                    return zip_nested_const(&nr.signs, &l_ok, &diffs, true, m);
                }
                Err(CertError::UnsupportedOperator)
            }
            _ => Err(CertError::UnsupportedOperator),
        }
    }
}

fn zip_nested_const(
    nested_signs: &[Option<i8>],
    other_ok: &[bool],
    diffs: &[Option<i8>],
    flip: bool,
    m: &mut Meter<'_>,
) -> Result<Vec<OrderingCell>> {
    m.pay(nested_signs.len(), nested_signs.len().saturating_mul(16))?;
    let mut out = Vec::with_capacity(nested_signs.len());
    for i in 0..nested_signs.len() {
        let (left, right) = if flip {
            (other_ok[i], nested_signs[i].is_some())
        } else {
            (nested_signs[i].is_some(), other_ok[i])
        };
        let difference = if left && right {
            let d = diffs[i].ok_or(CertError::ProblemConclusionMismatch)?;
            if flip { -d } else { d }
        } else {
            0
        };
        out.push(OrderingCell {
            left,
            right,
            difference,
        });
    }
    Ok(out)
}

fn compare_nested_pair(
    l: &NestedLog,
    r: &NestedLog,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<OrderingCell>> {
    if l.abs || r.abs || l.scale.is_zero() || r.scale.is_zero() {
        return Err(CertError::UnsupportedOperator);
    }
    let ratio_b = match (&l.outer_base, &r.outer_base) {
        (None, None) => Q::one(),
        (Some(bl), Some(br)) => ratio(br, bl, m)?.ok_or(CertError::UnsupportedOperator)?,
        _ => return Err(CertError::UnsupportedOperator),
    };
    let eff_r = r.scale.checked_div(&ratio_b, m.bits())?;
    if eff_r != l.scale {
        return Err(CertError::UnsupportedOperator);
    }
    let base_s = l
        .outer_base
        .as_ref()
        .map(|b| factor_signs(b, line, m))
        .transpose()?;
    let lv = Value::Log(Box::new(l.inner.duplicate(m)?));
    let rv = Value::Log(Box::new(r.inner.duplicate(m)?));
    let inner_cmp = Log::compare(&lv, &rv, line, m)?;
    let s_dir = l.scale.sign_i8();
    m.pay(line.len(), line.len().saturating_mul(16))?;
    let mut out = Vec::with_capacity(line.len());
    for (i, ic) in inner_cmp.into_iter().enumerate() {
        let left = l.signs[i].is_some();
        let right = r.signs[i].is_some();
        let difference = if left && right {
            if !ic.left || !ic.right {
                return Err(CertError::ProblemConclusionMismatch);
            }
            let bd = match &base_s {
                None => 1i8,
                Some(v) => v[i]
                    .filter(|&x| x != 0)
                    .ok_or(CertError::ProblemConclusionMismatch)?,
            };
            s_dir * bd * ic.difference
        } else {
            0
        };
        out.push(OrderingCell {
            left,
            right,
            difference,
        });
    }
    Ok(out)
}
