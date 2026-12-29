//! Shared-argument constant-base logarithmic linear combinations (sign-only
//! `Factored { exact: false }`) and homogeneous degree-2 logarithmic forms
//! `a*u^2 + b*u*v + c*v^2` for `LinCombo` in `math-cert`.
use super::super::logarithm::{Log, LogBase, LogRat};
use super::super::{CertError, Meter, Op, Q, Result, Scalar, SignDomain, Value};
use super::alg::{alg_binary, alg_constant_value, const_alg, copy_alg};
use super::factored::Factored;
use super::lin_combo::{LinCombo, LinTerm};
use super::lin_lift::trans_proportional_ratio;
use super::poly::rat_pow_checked;
use super::surd_base::QuadBase;
use malachite_base::num::arithmetic::traits::Gcd;

const MAX_SHARED_BASE_EXP_SUM: u64 = 64;

#[derive(Clone, PartialEq, Eq)]
enum ConstLogBase {
    Prim(Q),
    Surd(QuadBase),
}

fn decide_shared_log_sign(groups: &[(ConstLogBase, Q)], m: &mut Meter<'_>) -> Result<Option<i8>> {
    if groups.is_empty() {
        return Ok(Some(0));
    }
    let first_sign = groups[0].1.sign_i8();
    if groups.iter().all(|(_, w)| w.sign_i8() == first_sign) {
        return Ok(Some(first_sign));
    }
    let [(ConstLogBase::Prim(b1), w1), (ConstLogBase::Prim(b2), w2)] = groups else {
        return Ok(None);
    };
    let (Ok((n1, d1)), Ok((n2, d2))) = (w1.exponent(), w2.exponent()) else {
        return Ok(None);
    };
    let Some(lcm_d) = (u64::from(d1) / u64::from(d1.gcd(d2))).checked_mul(u64::from(d2)) else {
        return Ok(None);
    };
    let (Some(m1), Some(m2)) = (
        n1.checked_mul((lcm_d / u64::from(d1)) as i64),
        n2.checked_mul((lcm_d / u64::from(d2)) as i64),
    ) else {
        return Ok(None);
    };
    let g = i64::try_from(m1.unsigned_abs().gcd(m2.unsigned_abs())).unwrap_or(1);
    let (e1, e2) = (m1 / g, m2 / g);
    if e1.unsigned_abs().saturating_add(e2.unsigned_abs()) > MAX_SHARED_BASE_EXP_SUM {
        return Ok(None);
    }
    let (Some(p1), Some(p2)) = (rat_pow_checked(b2, e1, m)?, rat_pow_checked(b1, e2, m)?) else {
        return Ok(None);
    };
    let prod = p1.checked_mul(&p2, m.bits())?;
    Ok(Some(match prod.cmp_exact(&Q::one()) {
        core::cmp::Ordering::Greater => 1,
        core::cmp::Ordering::Less => -1,
        core::cmp::Ordering::Equal => 0,
    }))
}

type SharedGroups<'a> = (Vec<(ConstLogBase, Q)>, (&'a Value, &'a Value));

fn collect_shared_log_groups<'a>(
    combo: &'a LinCombo,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<SharedGroups<'a>>> {
    let bits = m.bits();
    let mut a0_pair: Option<(&'a Value, &'a Value)> = None;
    let mut groups: Vec<(ConstLogBase, Q)> = Vec::new();
    for term in &combo.terms {
        let Some(c) = alg_constant_value(&term.alg, line, m)? else {
            return Ok(None);
        };
        let Some(Value::Log(lg)) = &term.trans else {
            return Ok(None);
        };
        let Log::Rat(lr) = lg.as_ref() else {
            return Ok(None);
        };
        let Some((a1, c0)) = lr.linear_parts() else {
            return Ok(None);
        };
        if !c0.is_zero() || a1.is_zero() {
            return Ok(None);
        }
        let base_key = match &lr.base {
            LogBase::Prim(r) => ConstLogBase::Prim(r.clone()),
            LogBase::Surd(qb) => ConstLogBase::Surd(qb.clone()),
            _ => return Ok(None),
        };
        let (p, q) = if let Some(a0) = a0_pair {
            let Some((p, 0, q)) =
                LogRat::align_raw_args(&LogBase::Natural, (&lr.arg_num, &lr.arg_den), a0, line, m)?
            else {
                return Ok(None);
            };
            (p, q)
        } else {
            a0_pair = Some((&lr.arg_num, &lr.arg_den));
            (1i64, 1u32)
        };
        let w = c
            .checked_mul(&a1, bits)?
            .checked_mul(&Q::from_pair(p, i64::from(q), bits)?, bits)?;
        if let Some((_, acc)) = groups.iter_mut().find(|(bk, _)| *bk == base_key) {
            *acc = acc.checked_add(&w, bits)?;
        } else {
            groups.push((base_key, w));
        }
    }
    groups.retain(|(_, w)| !w.is_zero());
    Ok(a0_pair.map(|pair| (groups, pair)))
}

/// Sign-only reduction of `sum c_i * log_{B_i}(A_i)` with constant `B_i > 1`
/// and power-aligned arguments `A_i^{q_i} == A_0^{p_i}` into
/// `Factored { exact: false, sign: sign(K), num: [(A_0 - 1, false)] }`.
pub(super) fn try_reduce_shared_arg_logs(
    combo: &LinCombo,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    if combo.terms.len() < 2 {
        return Ok(None);
    }
    let Some((groups, (a0_num, a0_den))) = collect_shared_log_groups(combo, line, m)? else {
        return Ok(None);
    };
    let Some(sign_k) = decide_shared_log_sign(&groups, m)? else {
        return Ok(None);
    };
    if sign_k == 0 {
        return Ok(Some(Value::Scalar(Scalar::checked(
            Vec::new(),
            vec![Q::one()],
            combo.valid.clone(),
        ))));
    }
    let a0_val = alg_binary(Op::Divide, a0_num, a0_den, line, m)?;
    let diff = alg_binary(Op::Subtract, &a0_val, &const_alg(Q::one(), line), line, m)?;
    Ok(Some(Value::Factored(Box::new(Factored {
        sign: sign_k,
        num: vec![(diff, false)],
        den: Vec::new(),
        guards: Vec::new(),
        valid: combo.valid.clone(),
        exact: false,
    }))))
}

enum QuadTerm {
    Sq(Q, Box<LogRat>),
    Prod(Q, Box<LogRat>, Box<LogRat>),
}

fn unit_log_rat(lr: &LogRat, m: &mut Meter<'_>) -> Result<LogRat> {
    Ok(LogRat {
        base: lr.base.duplicate(m)?,
        arg_num: Box::new(copy_alg(&lr.arg_num, m)?),
        arg_den: Box::new(copy_alg(&lr.arg_den, m)?),
        num: vec![Q::zero(), Q::one()],
        den: vec![Q::one()],
        guards: Vec::new(),
        valid: lr.valid.clone(),
    })
}

fn extract_factored_quad(f: &Factored, c: &Q, m: &mut Meter<'_>) -> Result<Option<QuadTerm>> {
    if !f.exact || !f.den.is_empty() || !f.guards.is_empty() || f.num.len() != 2 {
        return Ok(None);
    }
    let (Value::Log(l1), Value::Log(l2)) = (&f.num[0].0, &f.num[1].0) else {
        return Ok(None);
    };
    let (Log::Rat(r1), Log::Rat(r2)) = (l1.as_ref(), l2.as_ref()) else {
        return Ok(None);
    };
    let (Some((a1, c1)), Some((a2, c2))) = (r1.linear_parts(), r2.linear_parts()) else {
        return Ok(None);
    };
    if !c1.is_zero() || !c2.is_zero() || a1.is_zero() || a2.is_zero() {
        return Ok(None);
    }
    let bits = m.bits();
    let coeff = c
        .checked_mul(&Q::from_pair(i64::from(f.sign), 1, bits)?, bits)?
        .checked_mul(&a1, bits)?
        .checked_mul(&a2, bits)?;
    Ok(Some(QuadTerm::Prod(
        coeff,
        Box::new(unit_log_rat(r1, m)?),
        Box::new(unit_log_rat(r2, m)?),
    )))
}

fn extract_quad_term(
    t: &LinTerm,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<QuadTerm>> {
    let bits = m.bits();
    let Some(c) = alg_constant_value(&t.alg, line, m)? else {
        return Ok(None);
    };
    if c.is_zero() {
        return Ok(None);
    }
    match &t.trans {
        Some(Value::Log(lg)) => {
            let Log::Rat(lr) = lg.as_ref() else {
                return Ok(None);
            };
            if !lr.guards.is_empty()
                || lr.den.len() != 1
                || lr.den[0].is_zero()
                || lr.num.len() != 3
                || !lr.num[0].is_zero()
                || !lr.num[1].is_zero()
                || lr.num[2].is_zero()
            {
                return Ok(None);
            }
            let a2 = lr.num[2].checked_div(&lr.den[0], bits)?;
            Ok(Some(QuadTerm::Sq(
                c.checked_mul(&a2, bits)?,
                Box::new(unit_log_rat(lr, m)?),
            )))
        }
        Some(Value::Factored(f)) => extract_factored_quad(f, &c, m),
        _ => Ok(None),
    }
}

fn match_log_atom(
    cand: &LogRat,
    atoms: &mut Vec<LogRat>,
    valid: &[bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<(usize, Q)>> {
    let cv = Some(Value::Log(Box::new(Log::Rat(cand.duplicate(m)?))));
    for (idx, prev) in atoms.iter().enumerate() {
        let pv = Some(Value::Log(Box::new(Log::Rat(prev.duplicate(m)?))));
        if let Some(ratio) = trans_proportional_ratio(&pv, &cv, valid, line, m)? {
            return Ok(Some((idx, ratio)));
        }
    }
    if atoms.len() >= 2 {
        return Ok(None);
    }
    let idx = atoms.len();
    atoms.push(cand.duplicate(m)?);
    Ok(Some((idx, Q::one())))
}

pub(super) struct HomogQuad {
    u: LogRat,
    v: LogRat,
    a: Q,
    b: Q,
    c: Q,
}

pub(super) fn parse_homog_quad(
    combo: &LinCombo,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<HomogQuad>> {
    if !(2..=3).contains(&combo.terms.len()) {
        return Ok(None);
    }
    let bits = m.bits();
    let mut atoms = Vec::with_capacity(2);
    let (mut a, mut b, mut c) = (Q::zero(), Q::zero(), Q::zero());
    for term in &combo.terms {
        let Some(qt) = extract_quad_term(term, line, m)? else {
            return Ok(None);
        };
        match qt {
            QuadTerm::Sq(k, lr) => {
                let Some((idx, r)) = match_log_atom(&lr, &mut atoms, &combo.valid, line, m)? else {
                    return Ok(None);
                };
                let w = k.checked_mul(&r.checked_mul(&r, bits)?, bits)?;
                if idx == 0 {
                    a = a.checked_add(&w, bits)?;
                } else {
                    c = c.checked_add(&w, bits)?;
                }
            }
            QuadTerm::Prod(k, l1, l2) => {
                let (Some((i1, r1)), Some((i2, r2))) = (
                    match_log_atom(&l1, &mut atoms, &combo.valid, line, m)?,
                    match_log_atom(&l2, &mut atoms, &combo.valid, line, m)?,
                ) else {
                    return Ok(None);
                };
                let w = k.checked_mul(&r1, bits)?.checked_mul(&r2, bits)?;
                match (i1, i2) {
                    (0, 0) => a = a.checked_add(&w, bits)?,
                    (1, 1) => c = c.checked_add(&w, bits)?,
                    _ => b = b.checked_add(&w, bits)?,
                }
            }
        }
    }
    if atoms.len() != 2 {
        return Ok(None);
    }
    let v = atoms.pop().ok_or(CertError::UnsupportedOperator)?;
    let u = atoms.pop().ok_or(CertError::UnsupportedOperator)?;
    Ok(Some(HomogQuad { u, v, a, b, c }))
}

fn reduce_lin_pair(
    ku: &Q,
    u: &LogRat,
    kv: &Q,
    v: &LogRat,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let mut lu = u.duplicate(m)?;
    lu.num = vec![Q::zero(), ku.clone()];
    let mut lv = v.duplicate(m)?;
    lv.num = vec![Q::zero(), kv.clone()];
    let vu = Value::Log(Box::new(Log::Rat(lu)));
    let vv = Value::Log(Box::new(Log::Rat(lv)));
    let sum = Log::binary(Op::Add, &vu, Some(&vv), line, m)?;
    match sum {
        Value::LinCombo(lc) => lc.try_reduce_to_value(line, m),
        other => Ok(Some(other)),
    }
}

fn homog_disc_roots(a: &Q, b: &Q, c: &Q, bits: u64) -> Result<Option<(Q, Q)>> {
    let four = Q::from_pair(4, 1, bits)?;
    let disc = b
        .checked_mul(b, bits)?
        .checked_sub(&four.checked_mul(a, bits)?.checked_mul(c, bits)?, bits)?;
    if disc.sign_i8() < 0 {
        return Ok(None);
    }
    let k = if disc.is_zero() {
        Q::zero()
    } else {
        let Some(root) = disc.root_magnitude(2) else {
            return Ok(None);
        };
        root
    };
    let two_a = Q::from_pair(2, 1, bits)?.checked_mul(a, bits)?;
    Ok(Some((
        b.checked_sub(&k, bits)?.checked_div(&two_a, bits)?,
        b.checked_add(&k, bits)?.checked_div(&two_a, bits)?,
    )))
}

pub(super) fn try_factor_homog_quad(
    combo: &LinCombo,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Value>> {
    let Some(hq) = parse_homog_quad(combo, line, m)? else {
        return Ok(None);
    };
    let (f1, f2, lead) = if hq.a.is_zero() {
        let Some(lin) = reduce_lin_pair(&hq.b, &hq.u, &hq.c, &hq.v, line, m)? else {
            return Ok(None);
        };
        (Value::Log(Box::new(Log::Rat(hq.v))), lin, Q::one())
    } else if hq.c.is_zero() {
        let Some(lin) = reduce_lin_pair(&hq.a, &hq.u, &hq.b, &hq.v, line, m)? else {
            return Ok(None);
        };
        (Value::Log(Box::new(Log::Rat(hq.u))), lin, Q::one())
    } else {
        let Some((neg_r1, neg_r2)) = homog_disc_roots(&hq.a, &hq.b, &hq.c, m.bits())? else {
            return Ok(None);
        };
        let (Some(l1), Some(l2)) = (
            reduce_lin_pair(&Q::one(), &hq.u, &neg_r1, &hq.v, line, m)?,
            reduce_lin_pair(&Q::one(), &hq.u, &neg_r2, &hq.v, line, m)?,
        ) else {
            return Ok(None);
        };
        (l1, l2, hq.a)
    };
    let prod = Factored::combine(Op::Multiply, &f1, &f2, line, m)?;
    let out = if lead == Q::one() {
        prod
    } else {
        Factored::combine(
            Op::Multiply,
            &const_alg(lead, line),
            &Value::Factored(Box::new(prod)),
            line,
            m,
        )?
    };
    Ok(Some(Value::Factored(Box::new(out))))
}

/// Evaluates signs of a definite homogeneous quadratic form `a*u^2 + b*u*v + c*v^2`
/// (`b^2 - 4ac < 0`): returns `0` strictly where `u == 0 && v == 0` and `sign(a)`
/// elsewhere on `combo.valid`, failing closed if any sign is undecided.
pub(super) fn eval_definite_homog_quad(
    combo: &LinCombo,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Option<Vec<Option<i8>>>> {
    let Some(hq) = parse_homog_quad(combo, line, m)? else {
        return Ok(None);
    };
    if hq.a.is_zero() {
        return Ok(None);
    }
    let bits = m.bits();
    let four = Q::from_pair(4, 1, bits)?;
    let disc = hq.b.checked_mul(&hq.b, bits)?.checked_sub(
        &four.checked_mul(&hq.a, bits)?.checked_mul(&hq.c, bits)?,
        bits,
    )?;
    if disc.sign_i8() >= 0 {
        return Ok(None);
    }
    let (us, vs) = (hq.u.eval_signs(line, m)?, hq.v.eval_signs(line, m)?);
    let sa = hq.a.sign_i8();
    let mut out = Vec::with_capacity(line.len());
    for i in 0..line.len() {
        if !combo.valid[i] {
            out.push(None);
        } else {
            match (us[i], vs[i]) {
                (Some(0), Some(0)) => out.push(Some(0)),
                (Some(_), Some(_)) => out.push(Some(sa)),
                _ => return Err(CertError::CompletenessUnproved),
            }
        }
    }
    Ok(Some(out))
}
