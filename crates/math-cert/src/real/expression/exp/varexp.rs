//! Independent checked replay for variable-base exponentials `base^{exp}`
//! on the strict school real domain `base(x) > 0` in `math-cert`.
use super::super::logarithm::{Log, LogBase};
use super::super::{CertError, Meter, Op, OrderingCell, Q, Result, Scalar, SignDomain, Value};
use super::alg::{
    alg_binary, alg_constant_value, alg_defined_mask, alg_scale, const_alg, copy_alg,
    intersect_valid, is_algebraic, is_exp_operand, is_same_value, plain_const_with_mask,
    positive_mask, strict_const, value_defined,
};
use super::poly::{exact_log_int, primitive_base};
use super::{Exp, Factored};

#[derive(Debug)]
pub(in crate::real) struct VarExp {
    pub(super) base: Box<Value>,
    pub(super) exp: Box<Value>,
    pub(in crate::real::expression) valid: Vec<bool>,
}

fn ordering_const_sign(
    l: &[bool],
    r: &[bool],
    sign: i8,
    m: &mut Meter<'_>,
) -> Result<Vec<OrderingCell>> {
    m.pay(l.len(), l.len().saturating_mul(8))?;
    Ok(l.iter()
        .zip(r)
        .map(|(&left, &right)| OrderingCell {
            left,
            right,
            difference: if left && right { sign } else { 0 },
        })
        .collect())
}

fn ordering_product(
    l: &[bool],
    r: &[bool],
    r_pos: Option<&[bool]>,
    c1: &[OrderingCell],
    c2: &[OrderingCell],
    flip: i8,
    m: &mut Meter<'_>,
) -> Result<Vec<OrderingCell>> {
    m.pay(l.len(), l.len().saturating_mul(8))?;
    (0..l.len())
        .map(|i| {
            let (left, right) = (l[i], r[i]);
            let difference = if !left || !right {
                0
            } else if r_pos.is_some_and(|p| !p[i]) {
                flip
            } else {
                if !c1[i].left || !c1[i].right || !c2[i].left || !c2[i].right {
                    return Err(CertError::CompletenessUnproved);
                }
                flip * c1[i].difference * c2[i].difference
            };
            Ok(OrderingCell {
                left,
                right,
                difference,
            })
        })
        .collect()
}

fn simple_factored(v: &Value) -> Option<&Factored> {
    let Value::Factored(f) = v else {
        return None;
    };
    (f.exact
        && f.sign != 0
        && f.guards.is_empty()
        && !f.num.iter().chain(&f.den).any(|(_, even)| *even))
    .then_some(f.as_ref())
}

fn extract_scaled_factor<T>(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
    pick: impl Fn(&Value, &dyn SignDomain, &mut Meter<'_>) -> Result<Option<(Q, T, Vec<bool>)>>,
) -> Result<Option<(Q, T, Vec<bool>)>> {
    if let Some(hit) = pick(v, line, m)? {
        return Ok(Some(hit));
    }
    let Some(f) = simple_factored(v) else {
        return Ok(None);
    };
    let mut scale = Q::from_pair(i64::from(f.sign), 1, m.bits())?;
    let mut valid = f.valid.clone();
    let mut found: Option<T> = None;
    for (part, _) in &f.num {
        if let Some((c, item, mask)) = pick(part, line, m)? {
            if found.is_some() {
                return Ok(None);
            }
            scale = scale.checked_mul(&c, m.bits())?;
            valid = intersect_valid(&valid, &mask, m)?;
            found = Some(item);
        } else if let Some((c, mask)) = plain_const_with_mask(part, line, m)?
            && !c.is_zero()
        {
            scale = scale.checked_mul(&c, m.bits())?;
            valid = intersect_valid(&valid, &mask, m)?;
        } else {
            return Ok(None);
        }
    }
    for (part, _) in &f.den {
        let Some((c, mask)) = plain_const_with_mask(part, line, m)? else {
            return Ok(None);
        };
        if c.is_zero() {
            return Ok(None);
        }
        scale = scale.checked_div(&c, m.bits())?;
        valid = intersect_valid(&valid, &mask, m)?;
    }
    Ok(found.map(|item| (scale, item, valid)))
}

fn extract_scaled_varexp(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, VarExp, Vec<bool>)>> {
    extract_scaled_factor(v, line, m, |part, _, m| match part {
        Value::VarExp(ve) => Ok(Some((Q::one(), ve.duplicate(m)?, ve.valid.clone()))),
        _ => Ok(None),
    })
}

fn extract_scaled_exp(
    v: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(Q, Exp, Vec<bool>)>> {
    extract_scaled_factor(v, line, m, |part, line, m| match part {
        Value::Exp(e) if e.is_monomial() && !e.num.is_empty() && !e.den.is_empty() => {
            let c = e.num[0].checked_div(&e.den[0], m.bits())?;
            Ok(Some((c, e.duplicate(m)?, e.defined_mask(line, m)?)))
        }
        _ => Ok(None),
    })
}

fn pick_log_base(
    k: &Q,
    lhs_exp: &Value,
    rhs: Option<(&Value, &Value)>,
    m: &mut Meter<'_>,
) -> Result<Option<Q>> {
    if *k != Q::one() {
        return Ok(primitive_base(k, m)?.map(|(r, _)| r));
    }
    if let Some((rb, _)) = rhs
        && let Some(c) = strict_const(rb, m)?
        && c.sign_i8() > 0
        && c != Q::one()
    {
        return Ok(primitive_base(&c, m)?.map(|(r, _)| r));
    }
    let prim_of = |x: &Value| match x {
        Value::Log(l) => match l.as_ref() {
            Log::Rat(lr) => match &lr.base {
                LogBase::Prim(r) => Some(r.clone()),
                _ => None,
            },
            Log::Prod(_) => None,
        },
        _ => None,
    };
    if let Some(r) = prim_of(lhs_exp).or_else(|| rhs.and_then(|(_, re)| prim_of(re))) {
        return Ok(Some(r));
    }
    Ok(Some(Q::from_pair(2, 1, m.bits())?))
}

struct LogCmp<'a> {
    l: &'a [bool],
    r: &'a [bool],
    r_pos: Option<&'a [bool]>,
    flip: i8,
}

impl<'a> LogCmp<'a> {
    fn plain(l: &'a [bool], r: &'a [bool], flip: i8) -> Self {
        Self {
            l,
            r,
            r_pos: None,
            flip,
        }
    }
}

fn compare_via_log(
    v1: &VarExp,
    k: &Q,
    rhs: Option<(&Value, &Value)>,
    cfg: LogCmp<'_>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<OrderingCell>> {
    let Some(r) = pick_log_base(k, &v1.exp, rhs, m)? else {
        return Err(CertError::UnsupportedOperator);
    };
    if r <= Q::one() {
        return Err(CertError::UnsupportedOperator);
    }
    let Some(m_k) = exact_log_int(k, &r, m)? else {
        return Err(CertError::UnsupportedOperator);
    };
    let r_val = const_alg(r, line);
    let l_log = Log::read(&v1.base, Some(&r_val), line, m)?;
    let lhs_side = alg_binary(Op::Multiply, &v1.exp, &l_log, line, m)?;
    let rhs_side = match rhs {
        None => const_alg(Q::from_pair(m_k, 1, m.bits())?, line),
        Some((rb, re)) => {
            let r_log = Log::read(rb, Some(&r_val), line, m)?;
            let term = alg_binary(Op::Multiply, re, &r_log, line, m)?;
            if m_k == 0 {
                term
            } else {
                let mk = const_alg(Q::from_pair(m_k, 1, m.bits())?, line);
                alg_binary(Op::Add, &term, &mk, line, m)?
            }
        }
    };
    let cmp = lhs_side.compare(&rhs_side, line, m)?;
    m.pay(line.len(), line.len().saturating_mul(8))?;
    (0..line.len())
        .map(|i| {
            let (left, right) = (cfg.l[i], cfg.r[i]);
            let difference = if !left || !right {
                0
            } else if cfg.r_pos.is_some_and(|p| !p[i]) {
                cfg.flip
            } else {
                if !cmp[i].left || !cmp[i].right {
                    return Err(CertError::CompletenessUnproved);
                }
                cfg.flip * cmp[i].difference
            };
            Ok(OrderingCell {
                left,
                right,
                difference,
            })
        })
        .collect()
}

fn compare_against_const(
    v1: &VarExp,
    k: &Q,
    defs: (&[bool], &[bool]),
    flip: i8,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<OrderingCell>> {
    if k.sign_i8() <= 0 {
        return ordering_const_sign(defs.0, defs.1, flip, m);
    }
    if *k == Q::one() {
        let c1 = v1.base.compare(&const_alg(Q::one(), line), line, m)?;
        let c2 = v1.exp.compare(&const_alg(Q::zero(), line), line, m)?;
        return ordering_product(defs.0, defs.1, None, &c1, &c2, flip, m);
    }
    compare_via_log(v1, k, None, LogCmp::plain(defs.0, defs.1, flip), line, m)
}

impl VarExp {
    pub(in crate::real::expression) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        m.pay(self.valid.len(), size_of::<Self>() + self.valid.len())?;
        Ok(Self {
            base: Box::new(copy_alg(&self.base, m)?),
            exp: Box::new(copy_alg(&self.exp, m)?),
            valid: self.valid.clone(),
        })
    }

    pub(super) fn from_power(
        base: &Value,
        exponent: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        if !is_algebraic(base) || !is_exp_operand(exponent) {
            return Err(CertError::UnsupportedOperator);
        }
        let b_pos = positive_mask(base, line, m)?;
        let b_def = alg_defined_mask(base, line, m)?;
        let e_def = alg_defined_mask(exponent, line, m)?;
        let valid = intersect_valid(&intersect_valid(&b_pos, &b_def, m)?, &e_def, m)?;
        if let Some(res) =
            super::super::logarithm::try_var_log_collapse(base, exponent, &valid, line, m)?
        {
            return Ok(res);
        }
        if let Some(res) =
            super::super::logarithm::try_var_log_base_swap(base, exponent, &valid, line, m)?
        {
            return Ok(res);
        }
        Ok(Value::VarExp(Box::new(Self {
            base: Box::new(copy_alg(base, m)?),
            exp: Box::new(copy_alg(exponent, m)?),
            valid,
        })))
    }

    pub(in crate::real) fn defined_mask(&self, m: &mut Meter<'_>) -> Result<Vec<bool>> {
        m.pay(self.valid.len(), self.valid.len())?;
        Ok(self.valid.clone())
    }

    pub(in crate::real) fn signs(&self, m: &mut Meter<'_>) -> Result<Vec<Option<i8>>> {
        m.pay(self.valid.len(), self.valid.len())?;
        Ok(self.valid.iter().map(|&ok| ok.then_some(1)).collect())
    }

    pub(super) fn power_value(
        &self,
        exponent: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        let e_def = alg_defined_mask(exponent, line, m)?;
        let valid = intersect_valid(&self.valid, &e_def, m)?;
        if let Some(c) = alg_constant_value(exponent, line, m)?
            && c.is_zero()
        {
            return Ok(Value::Scalar(Scalar::checked(
                vec![Q::one()],
                vec![Q::one()],
                valid,
            )));
        }
        if !is_exp_operand(exponent) {
            return Err(CertError::UnsupportedOperator);
        }
        let prod = alg_binary(Op::Multiply, &self.exp, exponent, line, m)?;
        if !is_exp_operand(&prod) {
            return Err(CertError::UnsupportedOperator);
        }
        Ok(Value::VarExp(Box::new(Self {
            base: Box::new(copy_alg(&self.base, m)?),
            exp: Box::new(prod),
            valid,
        })))
    }

    pub(in crate::real::expression) fn combine(
        op: Op,
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        if matches!(op, Op::Multiply | Op::Divide)
            && let (Value::VarExp(a), Value::VarExp(d)) = (lhs, rhs)
            && is_same_value(&a.base, &d.base, line, m)?
        {
            let op_e = if op == Op::Divide {
                Op::Subtract
            } else {
                Op::Add
            };
            if let Ok(next_exp) = alg_binary(op_e, &a.exp, &d.exp, line, m)
                && is_exp_operand(&next_exp)
            {
                let valid = intersect_valid(&a.valid, &d.valid, m)?;
                return Ok(Value::VarExp(Box::new(Self {
                    base: Box::new(copy_alg(&a.base, m)?),
                    exp: Box::new(next_exp),
                    valid,
                })));
            }
        }
        if matches!(op, Op::Multiply | Op::Divide) {
            return Ok(Value::Factored(Box::new(Factored::combine(
                op, lhs, rhs, line, m,
            )?)));
        }
        if matches!(op, Op::Add | Op::Subtract) {
            return super::LinCombo::combine(op, lhs, rhs, line, m);
        }
        Err(CertError::UnsupportedOperator)
    }

    pub(in crate::real::expression) fn try_compare(
        a: &Value,
        b: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Vec<OrderingCell>>> {
        if let Some((s1, v1, l_def)) = extract_scaled_varexp(a, line, m)? {
            return Ok(Some(Self::compare_scaled(&s1, &v1, &l_def, b, line, m)?));
        }
        if let Some((s2, v2, r_def)) = extract_scaled_varexp(b, line, m)? {
            return Ok(Some(
                Self::compare_scaled(&s2, &v2, &r_def, a, line, m)?
                    .into_iter()
                    .map(|c| OrderingCell {
                        left: c.right,
                        right: c.left,
                        difference: -c.difference,
                    })
                    .collect(),
            ));
        }
        Ok(None)
    }

    fn compare_against_varexp(
        s1: &Q,
        v1: &Self,
        l_def: &[bool],
        rhs: (Q, Self, Vec<bool>),
        flip: i8,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let (s2, v2, r_def) = rhs;
        let k = s2.checked_div(s1, m.bits())?;
        if k.sign_i8() <= 0 {
            return ordering_const_sign(l_def, &r_def, flip, m);
        }
        if k == Q::one() && is_same_value(&v1.base, &v2.base, line, m)? {
            let c1 = v1.base.compare(&const_alg(Q::one(), line), line, m)?;
            let c2 = v1.exp.compare(&v2.exp, line, m)?;
            return ordering_product(l_def, &r_def, None, &c1, &c2, flip, m);
        }
        if k == Q::one() && is_same_value(&v1.exp, &v2.exp, line, m)? {
            let c1 = v1.exp.compare(&const_alg(Q::zero(), line), line, m)?;
            let c2 = v1.base.compare(&v2.base, line, m)?;
            return ordering_product(l_def, &r_def, None, &c1, &c2, flip, m);
        }
        let cfg = LogCmp::plain(l_def, &r_def, flip);
        compare_via_log(v1, &k, Some((&v2.base, &v2.exp)), cfg, line, m)
    }

    fn compare_scaled(
        s1: &Q,
        v1: &Self,
        l_def: &[bool],
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let (flip, bits) = (s1.sign_i8(), m.bits());
        if let Some((c, r_def)) = plain_const_with_mask(rhs, line, m)? {
            let k = c.checked_div(s1, bits)?;
            return compare_against_const(v1, &k, (l_def, &r_def), flip, line, m);
        }
        if let Some(ve_rhs) = extract_scaled_varexp(rhs, line, m)? {
            return Self::compare_against_varexp(s1, v1, l_def, ve_rhs, flip, line, m);
        }
        if let Some((c, e_mon, r_def)) = extract_scaled_exp(rhs, line, m)? {
            let k = c.checked_div(s1, bits)?;
            if k.sign_i8() <= 0 {
                return ordering_const_sign(l_def, &r_def, flip, m);
            }
            if e_mon.scale_base == Q::one() {
                return compare_against_const(v1, &k, (l_def, &r_def), flip, line, m);
            }
            let rb = const_alg(e_mon.scale_base, line);
            let cfg = LogCmp::plain(l_def, &r_def, flip);
            return compare_via_log(v1, &k, Some((&rb, &e_mon.scale_exp)), cfg, line, m);
        }
        if is_algebraic(rhs) {
            let r_def = value_defined(rhs, line, m)?;
            let rhs_norm = alg_scale(rhs, &Q::one().checked_div(s1, bits)?, line, m)?;
            let r_pos = positive_mask(&rhs_norm, line, m)?;
            if let Some((p, q)) =
                super::super::logarithm::match_varexp_power_pair(&v1.base, &rhs_norm, line, m)?
            {
                let c1 = v1.base.compare(&const_alg(Q::one(), line), line, m)?;
                let target = Q::from_pair(p, i64::from(q), bits)?;
                let c2 = v1.exp.compare(&const_alg(target, line), line, m)?;
                return ordering_product(l_def, &r_def, Some(&r_pos), &c1, &c2, flip, m);
            }
            let one = const_alg(Q::one(), line);
            let cfg = LogCmp {
                l: l_def,
                r: &r_def,
                r_pos: Some(&r_pos),
                flip,
            };
            return compare_via_log(v1, &Q::one(), Some((&rhs_norm, &one)), cfg, line, m);
        }
        Err(CertError::UnsupportedOperator)
    }
}
