//! Independent finite linear combinations `sum_i alg_i * trans_i` in `math-cert`.
//! Domain restrictions of every ingested operand are accumulated eagerly in
//! `valid` and preserved even when terms merge or cancel to zero.
use super::super::domain::mask_value;
use super::super::logarithm::{Log, LogRat};
use super::super::{CertError, Meter, Op, OrderingCell, Q, Result, Scalar, SignDomain, Value};
use super::alg::{
    alg_binary, alg_constant_value, alg_defined_mask, alg_scale, const_alg, copy_alg,
    intersect_valid, is_algebraic, value_defined,
};
use super::factored::Factored;
use super::lin_factor::{eval_varexp_lin_pair, try_factor_four_term, try_factor_rank1};
use super::lin_lift::{
    copy_trans, expand_exp_terms, expand_log_rat_terms, lift_factored, mul_term_exp,
    trans_proportional_ratio,
};
use super::lin_quad::{
    eval_definite_homog_quad, try_factor_homog_quad, try_reduce_shared_arg_logs,
};
use super::{Exp, SurdExp};
use crate::poly_q;

const MAX_LIN_RAW: usize = 16;
const MAX_LIN_TERMS: usize = 8;

#[derive(Debug)]
pub(super) struct LinTerm {
    pub(super) alg: Value,
    pub(super) trans: Option<Value>,
}

#[derive(Debug)]
pub(in crate::real) struct LinCombo {
    pub(super) terms: Vec<LinTerm>,
    pub(in crate::real::expression) valid: Vec<bool>,
}

pub(super) fn mask_covers(required: &[bool], actual: &[bool]) -> bool {
    required.len() == actual.len() && required.iter().zip(actual).all(|(&req, &ok)| !req || ok)
}

impl LinCombo {
    pub(in crate::real::expression) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        m.pay(self.valid.len(), size_of::<Self>() + self.valid.len())?;
        let mut terms = Vec::with_capacity(self.terms.len());
        for t in &self.terms {
            terms.push(LinTerm {
                alg: copy_alg(&t.alg, m)?,
                trans: match &t.trans {
                    None => None,
                    Some(v) => Some(copy_trans(v, m)?),
                },
            });
        }
        Ok(Self {
            terms,
            valid: self.valid.clone(),
        })
    }

    pub(in crate::real) fn negate(
        mut self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let neg1 = Q::from_pair(-1, 1, m.bits())?;
        for t in &mut self.terms {
            t.alg = alg_scale(&t.alg, &neg1, line, m)?;
        }
        Ok(self)
    }

    pub(in crate::real) fn defined_mask(&self, m: &mut Meter<'_>) -> Result<Vec<bool>> {
        m.pay(self.valid.len(), self.valid.len())?;
        Ok(self.valid.clone())
    }

    pub(super) fn from_value(
        v: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        if let Value::LinCombo(lc) = v {
            return Ok(Some(lc.duplicate(m)?));
        }
        if let Value::Factored(f) = v {
            return lift_factored(f, line, m);
        }
        let mut valid = value_defined(v, line, m)?;
        let terms = if is_algebraic(v) {
            vec![LinTerm {
                alg: copy_alg(v, m)?,
                trans: None,
            }]
        } else if let Value::Exp(e) = v {
            let one = const_alg(Q::one(), line);
            let Some(ts) = expand_exp_terms(e, &one, line, m)? else {
                return Ok(None);
            };
            ts
        } else if let Value::Log(l) = v {
            match l.as_ref() {
                Log::Rat(lr) => {
                    let one = const_alg(Q::one(), line);
                    expand_log_rat_terms(lr, &one, line, m)?
                }
                Log::Prod(lp) => {
                    let Some((scale, r0, r1, lp_dom)) = lp.try_as_log_rat_pair(line, m)? else {
                        return Ok(None);
                    };
                    valid = intersect_valid(&valid, &lp_dom, m)?;
                    let pair = Factored::combine(Op::Multiply, &r0, &r1, line, m)?;
                    vec![LinTerm {
                        alg: const_alg(scale, line),
                        trans: Some(Value::Factored(Box::new(pair))),
                    }]
                }
            }
        } else if matches!(v, Value::SurdExp(_) | Value::VarExp(_)) {
            vec![LinTerm {
                alg: const_alg(Q::one(), line),
                trans: Some(copy_trans(v, m)?),
            }]
        } else {
            return Ok(None);
        };
        let mut out = Self { terms, valid };
        out.drop_zero_terms(line, m)?;
        Ok(Some(out))
    }

    pub(super) fn drop_zero_terms(
        &mut self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        let mut kept = Vec::with_capacity(self.terms.len());
        for t in self.terms.drain(..) {
            if alg_constant_value(&t.alg, line, m)?.is_some_and(|c| c.is_zero()) {
                continue;
            }
            kept.push(t);
        }
        self.terms = kept;
        Ok(())
    }

    fn merge_like_terms(&mut self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<bool> {
        let raw = std::mem::take(&mut self.terms);
        let mut merged: Vec<LinTerm> = Vec::with_capacity(raw.len());
        for term in raw {
            if alg_constant_value(&term.alg, line, m)?.is_some_and(|c| c.is_zero()) {
                continue;
            }
            let mut hit = None;
            for (idx, prev) in merged.iter().enumerate() {
                if let Some(c) =
                    trans_proportional_ratio(&prev.trans, &term.trans, &self.valid, line, m)?
                {
                    hit = Some((idx, c));
                    break;
                }
            }
            if let Some((idx, c)) = hit {
                let scaled = alg_scale(&term.alg, &c, line, m)?;
                let sum_alg = alg_binary(Op::Add, &merged[idx].alg, &scaled, line, m)?;
                let s_def = alg_defined_mask(&sum_alg, line, m)?;
                self.valid = intersect_valid(&self.valid, &s_def, m)?;
                merged[idx].alg = sum_alg;
            } else {
                merged.push(term);
            }
        }
        self.terms = merged;
        self.drop_zero_terms(line, m)?;
        Ok(self.terms.len() <= MAX_LIN_TERMS)
    }

    pub(in crate::real::expression) fn combine(
        op: Op,
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        match op {
            Op::Add | Op::Subtract => Self::combine_add_sub(op, lhs, rhs, line, m),
            Op::Multiply => Self::combine_mul(lhs, rhs, line, m),
            Op::Divide => Self::combine_div(lhs, rhs, line, m),
            _ => Err(CertError::UnsupportedOperator),
        }
    }

    fn combine_add_sub(
        op: Op,
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        let Some(mut a) = Self::from_value(lhs, line, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        let Some(mut b) = Self::from_value(rhs, line, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        if op == Op::Subtract {
            b = b.negate(line, m)?;
        }
        if a.terms.len() + b.terms.len() > MAX_LIN_RAW {
            return Err(CertError::UnsupportedOperator);
        }
        a.valid = intersect_valid(&a.valid, &b.valid, m)?;
        a.terms.extend(b.terms);
        if !a.merge_like_terms(line, m)? {
            return Err(CertError::UnsupportedOperator);
        }
        if a.terms.len() <= 1
            && let Some(v) = a.try_reduce_to_value(line, m)?
        {
            return Ok(v);
        }
        Ok(Value::LinCombo(Box::new(a)))
    }

    fn combine_mul(
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        let (lc, other) = match (lhs, rhs) {
            (Value::LinCombo(lc), o) => (lc, o),
            (o, Value::LinCombo(lc)) => (lc, o),
            _ => return Err(CertError::UnsupportedOperator),
        };
        if is_algebraic(other) {
            let mut out = lc.duplicate(m)?;
            let o_def = alg_defined_mask(other, line, m)?;
            out.valid = intersect_valid(&out.valid, &o_def, m)?;
            for t in &mut out.terms {
                t.alg = alg_binary(Op::Multiply, &t.alg, other, line, m)?;
            }
            out.drop_zero_terms(line, m)?;
            return Ok(Value::LinCombo(Box::new(out)));
        }
        if let Value::Exp(em) = other
            && em.is_monomial()
            && lc.terms.iter().all(|t| {
                t.trans.is_none() || matches!(&t.trans, Some(Value::Exp(e)) if e.is_monomial())
            })
        {
            let mut out = lc.duplicate(m)?;
            let e_def = em.defined_mask(line, m)?;
            out.valid = intersect_valid(&out.valid, &e_def, m)?;
            for t in &mut out.terms {
                t.trans = mul_term_exp(t.trans.take(), em, &mut t.alg, line, m)?;
            }
            out.drop_zero_terms(line, m)?;
            return Ok(Value::LinCombo(Box::new(out)));
        }
        let Some(reduced) = lc.try_reduce_to_value(line, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        Ok(Value::Factored(Box::new(Factored::combine(
            Op::Multiply,
            &reduced,
            other,
            line,
            m,
        )?)))
    }

    fn combine_div(
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        let Value::LinCombo(lc) = lhs else {
            let Some(r_red) = (match rhs {
                Value::LinCombo(r) => r.try_reduce_to_value(line, m)?,
                _ => None,
            }) else {
                return Err(CertError::UnsupportedOperator);
            };
            return Ok(Value::Factored(Box::new(Factored::combine(
                Op::Divide,
                lhs,
                &r_red,
                line,
                m,
            )?)));
        };
        if is_algebraic(rhs) {
            let mut out = lc.duplicate(m)?;
            let r_signs = rhs.signs(line, m)?;
            for (v, s) in out.valid.iter_mut().zip(r_signs) {
                *v &= matches!(s, Some(x) if x != 0);
            }
            if out.valid.iter().all(|v| !*v) {
                out.terms.clear();
                return Ok(Value::LinCombo(Box::new(out)));
            }
            for t in &mut out.terms {
                t.alg = alg_binary(Op::Divide, &t.alg, rhs, line, m)?;
            }
            out.drop_zero_terms(line, m)?;
            return Ok(Value::LinCombo(Box::new(out)));
        }
        let Some(l_red) = lc.try_reduce_to_value(line, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        Ok(Value::Factored(Box::new(Factored::combine(
            Op::Divide,
            &l_red,
            rhs,
            line,
            m,
        )?)))
    }

    pub(super) fn term_to_value(
        t: &LinTerm,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        let Some(tr) = &t.trans else {
            return copy_alg(&t.alg, m);
        };
        if let Some(c) = alg_constant_value(&t.alg, line, m)? {
            if let Value::Exp(e) = tr {
                let mut out = e.duplicate(m)?;
                out.num = poly_q::poly_scale(&c, &out.num, m.bits())?;
                return Ok(Value::Exp(Box::new(out.normalize(line, m)?)));
            }
            if let Value::SurdExp(s) = tr {
                let mut out = s.duplicate(m)?;
                out.num = poly_q::poly_scale(&c, &out.num, m.bits())?;
                return Ok(Value::SurdExp(Box::new(out.normalize(line, m)?)));
            }
            if matches!(tr, Value::Log(_)) {
                return Log::binary(Op::Multiply, &const_alg(c, line), Some(tr), line, m);
            }
        }
        Ok(Value::Factored(Box::new(Factored::combine(
            Op::Multiply,
            &t.alg,
            tr,
            line,
            m,
        )?)))
    }

    pub(super) fn try_reduce_to_value(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Option<Value>> {
        let raw = if self.terms.is_empty() {
            Some(Value::Scalar(Scalar::checked(
                Vec::new(),
                vec![Q::one()],
                self.valid.clone(),
            )))
        } else if self.terms.len() == 1 {
            Some(Self::term_to_value(&self.terms[0], line, m)?)
        } else if self.terms.len() == 2 {
            if let Some(v) = try_combine_two_terms(&self.terms[0], &self.terms[1], line, m)? {
                Some(v)
            } else if let Some(v) = try_reduce_shared_arg_logs(self, line, m)? {
                Some(v)
            } else if let Some(v) = try_factor_homog_quad(self, line, m)? {
                Some(v)
            } else if let Some(v) = try_factor_rank1(self, line, m)? {
                Some(v)
            } else {
                try_factor_four_term(self, line, m)?
            }
        } else if let Some(v) = try_reduce_shared_arg_logs(self, line, m)? {
            Some(v)
        } else if let Some(v) = try_factor_homog_quad(self, line, m)? {
            Some(v)
        } else if let Some(v) = try_factor_rank1(self, line, m)? {
            Some(v)
        } else {
            try_factor_four_term(self, line, m)?
        };
        let Some(v) = raw.filter(|x| !matches!(x, Value::LinCombo(_))) else {
            return Ok(None);
        };
        Ok(Some(mask_value(&v, &self.valid, m)?))
    }

    pub(in crate::real) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        if let Some(v) = self.try_reduce_to_value(line, m)? {
            return v.signs(line, m);
        }
        if let Some(s) = eval_definite_homog_quad(self, line, m)? {
            return Ok(s);
        }
        if let Some(s) = eval_varexp_lin_pair(self, line, m)? {
            return Ok(s);
        }
        Err(CertError::UnsupportedOperator)
    }

    pub(in crate::real::expression) fn compare_values(
        a: &Value,
        b: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let diff = Self::combine_add_sub(Op::Subtract, a, b, line, m)?;
        let (l_def, r_def) = (value_defined(a, line, m)?, value_defined(b, line, m)?);
        let d_signs = diff.signs(line, m)?;
        m.pay(line.len(), line.len().saturating_mul(8))?;
        (0..line.len())
            .map(|i| {
                let (left, right) = (l_def[i], r_def[i]);
                let difference = if left && right {
                    d_signs[i].ok_or(CertError::CompletenessUnproved)?
                } else {
                    0
                };
                Ok(OrderingCell {
                    left,
                    right,
                    difference,
                })
            })
            .collect()
    }
}

fn try_combine_two_terms(
    t0: &LinTerm,
    t1: &LinTerm,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let v0 = LinCombo::term_to_value(t0, line, m)?;
    let v1 = LinCombo::term_to_value(t1, line, m)?;
    if matches!((&v0, &v1), (Value::Log(_), _) | (_, Value::Log(_))) {
        if let Ok(Some(r)) = LogRat::combine_value(Op::Add, &v0, &v1, line, m) {
            return Ok(Some(Value::Log(Box::new(Log::Rat(r)))));
        }
        return Ok(None);
    }
    if let Ok(Some(f)) = Factored::try_add_sub(Op::Add, &v0, &v1, line, m) {
        return Ok(Some(Value::Factored(Box::new(f))));
    }
    if matches!((&v0, &v1), (Value::Exp(_), _) | (_, Value::Exp(_)))
        && let Ok(out) = Exp::combine(Op::Add, &v0, &v1, line, m)
        && !matches!(out, Value::LinCombo(_))
    {
        return Ok(Some(out));
    }
    if matches!((&v0, &v1), (Value::SurdExp(_), _) | (_, Value::SurdExp(_)))
        && let Ok(out) = SurdExp::combine(Op::Add, &v0, &v1, line, m)
        && !matches!(out, Value::LinCombo(_))
    {
        return Ok(Some(out));
    }
    Ok(None)
}
