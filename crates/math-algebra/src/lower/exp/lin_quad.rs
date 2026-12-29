//! Shared-argument constant-base logarithmic linear combinations (sign-only
//! `Factored { exact: false }`) and homogeneous degree-2 logarithmic forms
//! `a*u^2 + b*u*v + c*v^2` for `LinCombo` in `math-algebra`.
use super::super::logarithm::{Log, LogBase, LogRat};
use super::super::{Budget, Cover, Error, Form, Fraction, Item, Poly, Q, Result};
use super::alg::{alg_binary, alg_constant_value, const_alg, copy_alg};
use super::factored::Factored;
use super::lin_combo::{LinCombo, LinTerm};
use super::lin_lift::trans_proportional_ratio;
use super::poly::rat_pow_checked;
use super::surd_base::QuadBase;
use malachite::base::num::arithmetic::traits::Gcd;
use math_kernel::op;

const MAX_SHARED_BASE_EXP_SUM: u64 = 64;

#[derive(Clone, PartialEq, Eq)]
enum ConstLogBase {
    Prim(Q),
    Surd(QuadBase),
}

fn q_sign(q: &Q) -> i8 {
    match q.sign() {
        core::cmp::Ordering::Greater => 1,
        core::cmp::Ordering::Less => -1,
        core::cmp::Ordering::Equal => 0,
    }
}

fn decide_shared_log_sign(groups: &[(ConstLogBase, Q)], b: &mut Budget) -> Result<Option<i8>> {
    if groups.is_empty() {
        return Ok(Some(0));
    }
    let first_sign = q_sign(&groups[0].1);
    if groups.iter().all(|(_, w)| q_sign(w) == first_sign) {
        return Ok(Some(first_sign));
    }
    let [(ConstLogBase::Prim(b1), w1), (ConstLogBase::Prim(b2), w2)] = groups else {
        return Ok(None);
    };
    let (Some((n1, d1)), Some((n2, d2))) = (w1.exponent(), w2.exponent()) else {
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
    let (Some(p1), Some(p2)) = (rat_pow_checked(b2, e1, b)?, rat_pow_checked(b1, e2, b)?) else {
        return Ok(None);
    };
    let prod = p1.mul(&p2, b)?;
    Ok(Some(match prod.cmp(&Q::one()) {
        core::cmp::Ordering::Greater => 1,
        core::cmp::Ordering::Less => -1,
        core::cmp::Ordering::Equal => 0,
    }))
}

type SharedGroups<'a> = (Vec<(ConstLogBase, Q)>, (&'a Item, &'a Item));

fn collect_shared_log_groups<'a>(
    cover: &mut Cover,
    combo: &'a LinCombo,
    b: &mut Budget,
) -> Result<Option<SharedGroups<'a>>> {
    let mut a0_pair: Option<(&'a Item, &'a Item)> = None;
    let mut groups: Vec<(ConstLogBase, Q)> = Vec::new();
    for term in &combo.terms {
        let Some(c) = alg_constant_value(&term.alg, b)? else {
            return Ok(None);
        };
        let Some(Item::Log(lg)) = &term.trans else {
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
            let Some((p, 0, q)) = LogRat::align_raw_args(
                cover,
                &LogBase::Natural,
                (&lr.arg_num, &lr.arg_den),
                a0,
                b,
            )?
            else {
                return Ok(None);
            };
            (p, q)
        } else {
            a0_pair = Some((&lr.arg_num, &lr.arg_den));
            (1i64, 1u32)
        };
        let w = c.mul(&a1, b)?.mul(&Q::ratio(p, i64::from(q))?, b)?;
        if let Some((_, acc)) = groups.iter_mut().find(|(bk, _)| *bk == base_key) {
            *acc = acc.add(&w, b)?;
        } else {
            groups.push((base_key, w));
        }
    }
    groups.retain(|(_, w)| !w.is_zero());
    Ok(a0_pair.map(|pair| (groups, pair)))
}

pub(super) fn try_reduce_shared_arg_logs(
    cover: &mut Cover,
    combo: &LinCombo,
    b: &mut Budget,
) -> Result<Option<Item>> {
    if combo.terms.len() < 2 {
        return Ok(None);
    }
    let Some((groups, (a0_num, a0_den))) = collect_shared_log_groups(cover, combo, b)? else {
        return Ok(None);
    };
    let Some(sign_k) = decide_shared_log_sign(&groups, b)? else {
        return Ok(None);
    };
    if sign_k == 0 {
        return Ok(Some(Item::Value(
            Form::PLAIN,
            Fraction::constant(Q::zero()),
        )));
    }
    let a0_val = alg_binary(cover, op::DIV, a0_num, a0_den, b)?;
    let diff = alg_binary(cover, op::SUB, &a0_val, &const_alg(Q::one()), b)?;
    Ok(Some(Item::Factored(Box::new(Factored {
        sign: sign_k,
        num: vec![(diff, false)],
        den: Vec::new(),
        guards: Vec::new(),
        invalid: combo.invalid,
        exact: false,
    }))))
}

enum QuadTerm {
    Sq(Q, LogRat),
    Prod(Q, LogRat, LogRat),
}

fn unit_log_rat(lr: &LogRat, b: &mut Budget) -> Result<LogRat> {
    Ok(LogRat {
        base: lr.base.duplicate(b)?,
        arg_num: Box::new(copy_alg(&lr.arg_num, b)?),
        arg_den: Box::new(copy_alg(&lr.arg_den, b)?),
        num: Poly::variable(),
        den: Poly::one(),
        guards: Vec::new(),
        invalid: lr.invalid,
    })
}

fn extract_quad_term(t: &LinTerm, b: &mut Budget) -> Result<Option<QuadTerm>> {
    let Some(c) = alg_constant_value(&t.alg, b)? else {
        return Ok(None);
    };
    if c.is_zero() {
        return Ok(None);
    }
    match &t.trans {
        Some(Item::Log(lg)) => {
            let Log::Rat(lr) = lg.as_ref() else {
                return Ok(None);
            };
            if !lr.guards.is_empty()
                || !lr.den.is_constant()
                || lr.den.coefficient(0).is_zero()
                || lr.num.degree() != Some(2)
                || !lr.num.coefficient(0).is_zero()
                || !lr.num.coefficient(1).is_zero()
            {
                return Ok(None);
            }
            let a2 = lr.num.coefficient(2).div(&lr.den.coefficient(0), b)?;
            Ok(Some(QuadTerm::Sq(c.mul(&a2, b)?, unit_log_rat(lr, b)?)))
        }
        Some(Item::Factored(f)) => {
            if !f.exact || !f.den.is_empty() || !f.guards.is_empty() || f.num.len() != 2 {
                return Ok(None);
            }
            let (Item::Log(l1), Item::Log(l2)) = (&f.num[0].0, &f.num[1].0) else {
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
            let coeff = c
                .mul(&Q::from(i64::from(f.sign)), b)?
                .mul(&a1, b)?
                .mul(&a2, b)?;
            Ok(Some(QuadTerm::Prod(
                coeff,
                unit_log_rat(r1, b)?,
                unit_log_rat(r2, b)?,
            )))
        }
        _ => Ok(None),
    }
}

fn match_log_atom(
    cover: &mut Cover,
    cand: &LogRat,
    atoms: &mut Vec<LogRat>,
    b: &mut Budget,
) -> Result<Option<(usize, Q)>> {
    let cv = Some(Item::Log(Box::new(Log::Rat(cand.duplicate(b)?))));
    for (idx, prev) in atoms.iter().enumerate() {
        let pv = Some(Item::Log(Box::new(Log::Rat(prev.duplicate(b)?))));
        if let Some(ratio) = trans_proportional_ratio(cover, &pv, &cv, b)? {
            return Ok(Some((idx, ratio)));
        }
    }
    if atoms.len() >= 2 {
        return Ok(None);
    }
    let idx = atoms.len();
    atoms.push(cand.duplicate(b)?);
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
    cover: &mut Cover,
    combo: &LinCombo,
    b: &mut Budget,
) -> Result<Option<HomogQuad>> {
    if !(2..=3).contains(&combo.terms.len()) {
        return Ok(None);
    }
    let mut atoms = Vec::with_capacity(2);
    let (mut a, mut bb, mut c) = (Q::zero(), Q::zero(), Q::zero());
    for term in &combo.terms {
        let Some(qt) = extract_quad_term(term, b)? else {
            return Ok(None);
        };
        match qt {
            QuadTerm::Sq(k, lr) => {
                let Some((idx, r)) = match_log_atom(cover, &lr, &mut atoms, b)? else {
                    return Ok(None);
                };
                let w = k.mul(&r.mul(&r, b)?, b)?;
                if idx == 0 {
                    a = a.add(&w, b)?;
                } else {
                    c = c.add(&w, b)?;
                }
            }
            QuadTerm::Prod(k, l1, l2) => {
                let (Some((i1, r1)), Some((i2, r2))) = (
                    match_log_atom(cover, &l1, &mut atoms, b)?,
                    match_log_atom(cover, &l2, &mut atoms, b)?,
                ) else {
                    return Ok(None);
                };
                let w = k.mul(&r1, b)?.mul(&r2, b)?;
                match (i1, i2) {
                    (0, 0) => a = a.add(&w, b)?,
                    (1, 1) => c = c.add(&w, b)?,
                    _ => bb = bb.add(&w, b)?,
                }
            }
        }
    }
    if atoms.len() != 2 {
        return Ok(None);
    }
    let v = atoms.pop().ok_or(Error::Invariant("homog quad"))?;
    let u = atoms.pop().ok_or(Error::Invariant("homog quad"))?;
    Ok(Some(HomogQuad { u, v, a, b: bb, c }))
}

fn reduce_lin_pair(
    cover: &mut Cover,
    ku: &Q,
    u: &LogRat,
    kv: &Q,
    v: &LogRat,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let mut lu = u.duplicate(b)?;
    lu.num = Poly::from_coefficients(vec![Q::zero(), ku.clone()]);
    let mut lv = v.duplicate(b)?;
    lv.num = Poly::from_coefficients(vec![Q::zero(), kv.clone()]);
    let vu = Item::Log(Box::new(Log::Rat(lu)));
    let vv = Item::Log(Box::new(Log::Rat(lv)));
    let sum = cover.log_binary(op::ADD, &vu, &vv, b)?;
    match sum {
        Item::LinCombo(lc) => lc.try_reduce_to_item(cover, b),
        other => Ok(Some(other)),
    }
}

pub(super) fn try_factor_homog_quad(
    cover: &mut Cover,
    combo: &LinCombo,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let Some(hq) = parse_homog_quad(cover, combo, b)? else {
        return Ok(None);
    };
    let (f1, f2, lead) = if hq.a.is_zero() {
        let Some(lin) = reduce_lin_pair(cover, &hq.b, &hq.u, &hq.c, &hq.v, b)? else {
            return Ok(None);
        };
        (Item::Log(Box::new(Log::Rat(hq.v))), lin, Q::one())
    } else if hq.c.is_zero() {
        let Some(lin) = reduce_lin_pair(cover, &hq.a, &hq.u, &hq.b, &hq.v, b)? else {
            return Ok(None);
        };
        (Item::Log(Box::new(Log::Rat(hq.u))), lin, Q::one())
    } else {
        let disc =
            hq.b.mul(&hq.b, b)?
                .sub(&Q::from(4).mul(&hq.a, b)?.mul(&hq.c, b)?, b)?;
        if disc.sign().is_lt() {
            return Ok(None);
        }
        let k = if disc.is_zero() {
            Q::zero()
        } else {
            let Some(root) = disc.exact_root(2, b)? else {
                return Ok(None);
            };
            root
        };
        let two_a = Q::from(2).mul(&hq.a, b)?;
        let neg_r1 = hq.b.sub(&k, b)?.div(&two_a, b)?;
        let neg_r2 = hq.b.add(&k, b)?.div(&two_a, b)?;
        let (Some(l1), Some(l2)) = (
            reduce_lin_pair(cover, &Q::one(), &hq.u, &neg_r1, &hq.v, b)?,
            reduce_lin_pair(cover, &Q::one(), &hq.u, &neg_r2, &hq.v, b)?,
        ) else {
            return Ok(None);
        };
        (l1, l2, hq.a)
    };
    let prod = Factored::combine(op::MUL, &f1, &f2, b)?;
    let out = if lead.is_one() {
        prod
    } else {
        Factored::combine(
            op::MUL,
            &const_alg(lead),
            &Item::Factored(Box::new(prod)),
            b,
        )?
    };
    Ok(Some(Item::Factored(Box::new(out))))
}

pub(super) fn emit_definite_homog_quad_cuts(
    cover: &mut Cover,
    combo: &LinCombo,
    b: &mut Budget,
) -> Result<bool> {
    let Some(hq) = parse_homog_quad(cover, combo, b)? else {
        return Ok(false);
    };
    if hq.a.is_zero() {
        return Ok(false);
    }
    let disc =
        hq.b.mul(&hq.b, b)?
            .sub(&Q::from(4).mul(&hq.a, b)?.mul(&hq.c, b)?, b)?;
    if !disc.sign().is_lt() {
        return Ok(false);
    }
    hq.u.cuts(cover, b)?;
    hq.v.cuts(cover, b)?;
    Ok(true)
}
