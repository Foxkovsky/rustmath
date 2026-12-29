//! Rank-1 proportional-algebraic and 4-term bilinear-exponential factoring
//! for `LinCombo` in `math-algebra`.
use super::super::logarithm::{Log, LogRat};
use super::super::{Budget, Cover, Item, Poly, Q, Result};
use super::alg::{alg_binary, alg_constant_value, alg_scale, const_alg, copy_alg};
use super::combine::combine_monomial_mul_div;
use super::factored::Factored;
use super::lin_combo::{LinCombo, LinTerm};
use super::lin_lift::unit_exp_one;
use super::poly::primitive_base;
use super::surd_extract::extract_const_in_field;
use super::{Exp, SurdExp, VarExp};
use math_kernel::op;

fn probe_alg_ratio(a_i: &Item, a0: &Item, b: &mut Budget) -> Result<Option<Q>> {
    let mut probe = Cover::default();
    let Ok(q) = alg_binary(&mut probe, op::DIV, a_i, a0, b) else {
        return Ok(None);
    };
    let Some(k) = alg_constant_value(&q, b)? else {
        return Ok(None);
    };
    if k.is_zero() {
        return Ok(None);
    }
    let scaled = alg_scale(&mut probe, a0, &k, b)?;
    let Ok(diff) = alg_binary(&mut probe, op::SUB, a_i, &scaled, b) else {
        return Ok(None);
    };
    Ok(alg_constant_value(&diff, b)?
        .is_some_and(|c| c.is_zero())
        .then_some(k))
}

fn scaled_trans_item(
    cover: &mut Cover,
    k: &Q,
    trans: &Option<Item>,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let Some(tr) = trans else {
        return Ok(Some(const_alg(k.clone())));
    };
    match tr {
        Item::Exp(e) => {
            let mut out = e.duplicate(b)?;
            out.num = out.num.scale(k, b)?;
            Ok(Some(Item::Exp(Box::new(out.normalize(cover, b)?))))
        }
        Item::SurdExp(s) => {
            let mut out = s.duplicate(b)?;
            out.num = out.num.scale(k, b)?;
            Ok(Some(Item::SurdExp(Box::new(out.normalize(cover, b)?))))
        }
        Item::Log(_) => Ok(Some(cover.log_binary(
            op::MUL,
            &const_alg(k.clone()),
            tr,
            b,
        )?)),
        _ => Ok(None),
    }
}

fn fold_trans_sum(
    cover: &mut Cover,
    acc: Item,
    next: Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    if matches!((&acc, &next), (Item::Log(_), _) | (_, Item::Log(_))) {
        return Ok(LogRat::combine_item(cover, op::ADD, &acc, &next, b)?
            .map(|r| Item::Log(Box::new(Log::Rat(r)))));
    }
    if matches!((&acc, &next), (Item::SurdExp(_), _) | (_, Item::SurdExp(_))) {
        let Ok(v) = SurdExp::combine(cover, op::ADD, &acc, &next, b) else {
            return Ok(None);
        };
        return Ok((!matches!(v, Item::LinCombo(_))).then_some(v));
    }
    if matches!((&acc, &next), (Item::Exp(_), _) | (_, Item::Exp(_))) {
        let Ok(v) = Exp::combine(cover, op::ADD, &acc, &next, b) else {
            return Ok(None);
        };
        return Ok((!matches!(v, Item::LinCombo(_))).then_some(v));
    }
    Ok(None)
}

pub(super) fn try_factor_rank1(
    cover: &mut Cover,
    combo: &LinCombo,
    b: &mut Budget,
) -> Result<Option<Item>> {
    if combo.terms.len() < 2 {
        return Ok(None);
    }
    let a0 = &combo.terms[0].alg;
    let mut ratios = Vec::with_capacity(combo.terms.len());
    ratios.push(Q::one());
    for term in &combo.terms[1..] {
        let Some(k) = probe_alg_ratio(&term.alg, a0, b)? else {
            return Ok(None);
        };
        ratios.push(k);
    }
    let Some(mut acc) = scaled_trans_item(cover, &ratios[0], &combo.terms[0].trans, b)? else {
        return Ok(None);
    };
    for (k, term) in ratios[1..].iter().zip(&combo.terms[1..]) {
        let Some(next) = scaled_trans_item(cover, k, &term.trans, b)? else {
            return Ok(None);
        };
        let Some(sum) = fold_trans_sum(cover, acc, next, b)? else {
            return Ok(None);
        };
        acc = sum;
    }
    let a0_copy = copy_alg(a0, b)?;
    Ok(Some(Item::Factored(Box::new(Factored::combine(
        op::MUL,
        &a0_copy,
        &acc,
        b,
    )?))))
}

fn expand_quad_surd_term(t: &LinTerm, b: &mut Budget) -> Result<Option<Vec<Exp>>> {
    if t.trans.is_some() {
        return Ok(None);
    }
    let Some((a, qb, d)) = extract_const_in_field(&t.alg, b)? else {
        return Ok(None);
    };
    if qb.is_zero() || d <= 1 {
        return Ok(None);
    }
    let Some((prim, k)) = primitive_base(&Q::from(d), b)? else {
        return Ok(None);
    };
    let mut surd_exp = unit_exp_one();
    surd_exp.scale_base = prim;
    *surd_exp.scale_exp = const_alg(Q::ratio(k, 2)?);
    surd_exp.num = Poly::constant(qb);
    let mut out = Vec::with_capacity(2);
    if !a.is_zero() {
        let mut c_exp = unit_exp_one();
        c_exp.num = Poly::constant(a);
        out.push(c_exp);
    }
    out.push(surd_exp);
    Ok(Some(out))
}

fn expand_to_four_monomials(combo: &LinCombo, b: &mut Budget) -> Result<Option<Vec<Exp>>> {
    if combo.terms.len() > 4 || combo.terms.len() < 3 {
        return Ok(None);
    }
    let mut monos = Vec::with_capacity(4);
    for t in &combo.terms {
        if let Some(c) = alg_constant_value(&t.alg, b)? {
            if c.is_zero() {
                return Ok(None);
            }
            let mut e = match &t.trans {
                None => unit_exp_one(),
                Some(Item::Exp(ex)) if ex.is_monomial() => ex.duplicate(b)?,
                _ => return Ok(None),
            };
            let prev_c = e.num.coefficient(0);
            e.num = Poly::constant(prev_c.mul(&c, b)?);
            monos.push(e);
        } else if let Some(mut parts) = expand_quad_surd_term(t, b)? {
            monos.append(&mut parts);
        } else {
            return Ok(None);
        }
    }
    Ok((monos.len() == 4).then_some(monos))
}

fn exp_monomials_equal(a: &Exp, d: &Exp, b: &mut Budget) -> Result<bool> {
    let mut probe = Cover::default();
    let Some(r) =
        combine_monomial_mul_div(&mut probe, op::DIV, a.duplicate(b)?, d.duplicate(b)?, b)?
    else {
        return Ok(false);
    };
    Ok(r.scale_base.is_one()
        && r.ratio_base.is_one()
        && r.num.is_constant()
        && r.den.is_constant()
        && r.num.coefficient(0) == r.den.coefficient(0))
}

fn fold_two_monomials(cover: &mut Cover, a: Exp, d: Exp, b: &mut Budget) -> Result<Option<Item>> {
    let va = Item::Exp(Box::new(a));
    let vd = Item::Exp(Box::new(d));
    if let Ok(out) = Exp::combine(cover, op::ADD, &va, &vd, b)
        && !matches!(out, Item::LinCombo(_))
    {
        return Ok(Some(out));
    }
    if let Ok(Some(f)) = Factored::try_add_sub(cover, op::ADD, &va, &vd, b) {
        return Ok(Some(Item::Factored(Box::new(f))));
    }
    Ok(None)
}

pub(super) fn try_factor_four_term(
    cover: &mut Cover,
    combo: &LinCombo,
    b: &mut Budget,
) -> Result<Option<Item>> {
    let Some(monos) = expand_to_four_monomials(combo, b)? else {
        return Ok(None);
    };
    let p0 = monos
        .iter()
        .position(|e| e.scale_base.is_one())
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
        let mut probe = Cover::default();
        let (Some(r), Some(r_chk)) = (
            combine_monomial_mul_div(
                &mut probe,
                op::DIV,
                monos[p2].duplicate(b)?,
                monos[p0].duplicate(b)?,
                b,
            )?,
            combine_monomial_mul_div(
                &mut probe,
                op::DIV,
                monos[p3].duplicate(b)?,
                monos[p1].duplicate(b)?,
                b,
            )?,
        ) else {
            continue;
        };
        if !exp_monomials_equal(&r, &r_chk, b)? {
            continue;
        }
        let Some(f1) =
            fold_two_monomials(cover, monos[p0].duplicate(b)?, monos[p1].duplicate(b)?, b)?
        else {
            continue;
        };
        let Some(f2) = fold_two_monomials(cover, unit_exp_one(), r, b)? else {
            continue;
        };
        return Ok(Some(Item::Factored(Box::new(Factored::combine(
            op::MUL,
            &f1,
            &f2,
            b,
        )?))));
    }
    Ok(None)
}

pub(super) fn emit_varexp_lin_pair_cuts(
    cover: &mut Cover,
    combo: &LinCombo,
    b: &mut Budget,
) -> Result<bool> {
    let [t0, t1] = combo.terms.as_slice() else {
        return Ok(false);
    };
    let (alg1, ve_item, alg2) = match (&t0.trans, &t1.trans) {
        (Some(v @ Item::VarExp(_)), None) => (&t0.alg, v, &t1.alg),
        (None, Some(v @ Item::VarExp(_))) => (&t1.alg, v, &t0.alg),
        _ => return Ok(false),
    };
    let zero = const_alg(Q::zero());
    cover.compare(alg1, &zero, b)?;
    cover.compare(alg2, &zero, b)?;
    if alg_constant_value(alg1, b)?.is_some_and(|c| c.is_zero()) {
        return Ok(true);
    }
    let neg_a2 = alg_scale(cover, alg2, &Q::from(-1), b)?;
    let ratio = alg_binary(cover, op::DIV, &neg_a2, alg1, b)?;
    let _ = VarExp::try_compare(cover, ve_item, &ratio, b);
    Ok(true)
}
