//! Independent rank-1 proportional-algebraic and 4-term bilinear-exponential
//! factoring for `LinCombo` in `math-cert`.
use super::super::logarithm::{Log, LogRat};
use super::super::{Meter, Op, Q, Result, SignDomain, Value};
use super::alg::{
    alg_binary, alg_constant_value, alg_defined_mask, alg_scale, const_alg, copy_alg, value_defined,
};
use super::combine::combine_monomial_mul_div;
use super::factored::Factored;
use super::lin_combo::{LinCombo, LinTerm, mask_covers};
use super::lin_lift::unit_exp_one;
use super::poly::primitive_base;
use super::surd_extract::extract_const_in_field;
use super::{Exp, SurdExp};
use crate::poly_q;

fn probe_alg_ratio(
    a_i: &Value,
    a0: &Value,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Q>> {
    let Ok(q) = alg_binary(Op::Divide, a_i, a0, line, m) else {
        return Ok(None);
    };
    let Some(k) = alg_constant_value(&q, line, m)? else {
        return Ok(None);
    };
    if k.is_zero() {
        return Ok(None);
    }
    let scaled = alg_scale(a0, &k, line, m)?;
    let Ok(diff) = alg_binary(Op::Subtract, a_i, &scaled, line, m) else {
        return Ok(None);
    };
    if !alg_constant_value(&diff, line, m)?.is_some_and(|c| c.is_zero()) {
        return Ok(None);
    }
    let d_def = alg_defined_mask(&diff, line, m)?;
    Ok(mask_covers(valid, &d_def).then_some(k))
}

fn scaled_trans_value(
    k: &Q,
    trans: &Option<Value>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let Some(tr) = trans else {
        return Ok(Some(const_alg(k.clone(), line)));
    };
    match tr {
        Value::Exp(e) => {
            let mut out = e.duplicate(m)?;
            out.num = poly_q::poly_scale(k, &out.num, m.bits())?;
            Ok(Some(Value::Exp(Box::new(out.normalize(line, m)?))))
        }
        Value::SurdExp(s) => {
            let mut out = s.duplicate(m)?;
            out.num = poly_q::poly_scale(k, &out.num, m.bits())?;
            Ok(Some(Value::SurdExp(Box::new(out.normalize(line, m)?))))
        }
        Value::Log(_) => Ok(Some(Log::binary(
            Op::Multiply,
            &const_alg(k.clone(), line),
            Some(tr),
            line,
            m,
        )?)),
        _ => Ok(None),
    }
}

fn fold_trans_sum(
    acc: Value,
    next: Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    if matches!((&acc, &next), (Value::Log(_), _) | (_, Value::Log(_))) {
        return Ok(LogRat::combine_value(Op::Add, &acc, &next, line, m)?
            .map(|r| Value::Log(Box::new(Log::Rat(r)))));
    }
    if matches!(
        (&acc, &next),
        (Value::SurdExp(_), _) | (_, Value::SurdExp(_))
    ) {
        let Ok(v) = SurdExp::combine(Op::Add, &acc, &next, line, m) else {
            return Ok(None);
        };
        return Ok((!matches!(v, Value::LinCombo(_))).then_some(v));
    }
    if matches!((&acc, &next), (Value::Exp(_), _) | (_, Value::Exp(_))) {
        let Ok(v) = Exp::combine(Op::Add, &acc, &next, line, m) else {
            return Ok(None);
        };
        return Ok((!matches!(v, Value::LinCombo(_))).then_some(v));
    }
    Ok(None)
}

pub(super) fn try_factor_rank1(
    combo: &LinCombo,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    if combo.terms.len() < 2 {
        return Ok(None);
    }
    let a0 = &combo.terms[0].alg;
    let mut ratios = Vec::with_capacity(combo.terms.len());
    ratios.push(Q::one());
    for term in &combo.terms[1..] {
        let Some(k) = probe_alg_ratio(&term.alg, a0, &combo.valid, line, m)? else {
            return Ok(None);
        };
        ratios.push(k);
    }
    let Some(mut acc) = scaled_trans_value(&ratios[0], &combo.terms[0].trans, line, m)? else {
        return Ok(None);
    };
    for (k, term) in ratios[1..].iter().zip(&combo.terms[1..]) {
        let Some(next) = scaled_trans_value(k, &term.trans, line, m)? else {
            return Ok(None);
        };
        let Some(sum) = fold_trans_sum(acc, next, line, m)? else {
            return Ok(None);
        };
        acc = sum;
    }
    let acc_def = value_defined(&acc, line, m)?;
    if !mask_covers(&combo.valid, &acc_def) {
        return Ok(None);
    }
    let a0_copy = copy_alg(a0, m)?;
    Ok(Some(Value::Factored(Box::new(Factored::combine(
        Op::Multiply,
        &a0_copy,
        &acc,
        line,
        m,
    )?))))
}

fn expand_quad_surd_term(
    t: &LinTerm,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Vec<Exp>>> {
    if t.trans.is_some() {
        return Ok(None);
    }
    let Some((a, b, d)) = extract_const_in_field(&t.alg, m)? else {
        return Ok(None);
    };
    if b.is_zero() || d <= 1 {
        return Ok(None);
    }
    let dq = Q::from_pair(d, 1, m.bits())?;
    let Some((prim, k)) = primitive_base(&dq, m)? else {
        return Ok(None);
    };
    let half_k = if k % 2 == 0 {
        Q::from_pair(k / 2, 1, m.bits())?
    } else {
        Q::from_pair(k, 2, m.bits())?
    };
    let mut surd_exp = unit_exp_one(line);
    surd_exp.scale_base = prim;
    *surd_exp.scale_exp = const_alg(half_k, line);
    surd_exp.num = vec![b];
    let mut out = Vec::with_capacity(2);
    if !a.is_zero() {
        let mut c_exp = unit_exp_one(line);
        c_exp.num = vec![a];
        out.push(c_exp);
    }
    out.push(surd_exp);
    Ok(Some(out))
}

fn expand_to_four_monomials(
    combo: &LinCombo,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Vec<Exp>>> {
    if combo.terms.len() > 4 || combo.terms.len() < 3 {
        return Ok(None);
    }
    let mut monos = Vec::with_capacity(4);
    for t in &combo.terms {
        if let Some(c) = alg_constant_value(&t.alg, line, m)? {
            if c.is_zero() {
                return Ok(None);
            }
            let mut e = match &t.trans {
                None => unit_exp_one(line),
                Some(Value::Exp(ex)) if ex.is_monomial() => ex.duplicate(m)?,
                _ => return Ok(None),
            };
            let prev_c = e.num.first().cloned().unwrap_or_else(Q::zero);
            e.num = vec![prev_c.checked_mul(&c, m.bits())?];
            monos.push(e);
        } else if let Some(mut parts) = expand_quad_surd_term(t, line, m)? {
            monos.append(&mut parts);
        } else {
            return Ok(None);
        }
    }
    Ok((monos.len() == 4).then_some(monos))
}

fn exp_monomials_equal(a: &Exp, b: &Exp, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<bool> {
    let Some(r) = combine_monomial_mul_div(Op::Divide, a.duplicate(m)?, b.duplicate(m)?, line, m)?
    else {
        return Ok(false);
    };
    Ok(r.scale_base == Q::one()
        && r.ratio_base == Q::one()
        && r.num.len() == 1
        && r.den.len() == 1
        && r.num[0] == r.den[0])
}

fn fold_two_monomials(
    a: Exp,
    b: Exp,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let va = Value::Exp(Box::new(a));
    let vb = Value::Exp(Box::new(b));
    if let Ok(out) = Exp::combine(Op::Add, &va, &vb, line, m)
        && !matches!(out, Value::LinCombo(_))
    {
        return Ok(Some(out));
    }
    if let Ok(Some(f)) = Factored::try_add_sub(Op::Add, &va, &vb, line, m) {
        return Ok(Some(Value::Factored(Box::new(f))));
    }
    Ok(None)
}

pub(super) fn try_factor_four_term(
    combo: &LinCombo,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let Some(monos) = expand_to_four_monomials(combo, line, m)? else {
        return Ok(None);
    };
    let p0 = monos
        .iter()
        .position(|e| e.scale_base == Q::one())
        .unwrap_or(0);
    let rest: Vec<usize> = (0..4).filter(|&i| i != p0).collect();
    let pairings = [
        (rest[0], rest[1], rest[2]),
        (rest[0], rest[2], rest[1]),
        (rest[1], rest[0], rest[2]),
        (rest[1], rest[2], rest[0]),
        (rest[2], rest[0], rest[1]),
        (rest[2], rest[1], rest[0]),
    ];
    for (p1, p2, p3) in pairings {
        let (Some(r), Some(r_chk)) = (
            combine_monomial_mul_div(
                Op::Divide,
                monos[p2].duplicate(m)?,
                monos[p0].duplicate(m)?,
                line,
                m,
            )?,
            combine_monomial_mul_div(
                Op::Divide,
                monos[p3].duplicate(m)?,
                monos[p1].duplicate(m)?,
                line,
                m,
            )?,
        ) else {
            continue;
        };
        if !exp_monomials_equal(&r, &r_chk, line, m)? {
            continue;
        }
        let Some(f1) =
            fold_two_monomials(monos[p0].duplicate(m)?, monos[p1].duplicate(m)?, line, m)?
        else {
            continue;
        };
        let Some(f2) = fold_two_monomials(unit_exp_one(line), r, line, m)? else {
            continue;
        };
        let (d1, d2) = (value_defined(&f1, line, m)?, value_defined(&f2, line, m)?);
        if !mask_covers(&combo.valid, &d1) || !mask_covers(&combo.valid, &d2) {
            continue;
        }
        return Ok(Some(Value::Factored(Box::new(Factored::combine(
            Op::Multiply,
            &f1,
            &f2,
            line,
            m,
        )?))));
    }
    Ok(None)
}
