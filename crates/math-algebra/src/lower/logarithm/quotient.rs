//! Logarithmic quotient addition and subtraction (`n1/D1 +/- n2/D2`,
//! subsuming reciprocal sums and homogeneous degree-2 log quotients) in
//! `math-algebra`.
use super::super::exp::alg::{alg_domain_cuts, alg_scale, const_alg, copy_alg, plain_const_value};
use super::super::exp::factored::Factored;
use super::super::exp::lin_combo::LinCombo;
use super::super::exp::lin_lift::trans_proportional_ratio;
use super::super::{Budget, Cover, Item, Poly, Q, Result};
use super::laws::as_recip_log;
use super::{Log, LogRat};
use math_kernel::op;

struct LogQuot {
    num: Item,
    den: Vec<LogRat>,
}

fn lin_log_from_poly(lr: &LogRat, p: &Poly, b: &mut Budget) -> Result<Item> {
    if p.is_constant() {
        return Ok(const_alg(p.coefficient(0)));
    }
    Ok(Item::Log(Box::new(Log::Rat(LogRat {
        base: lr.base.duplicate(b)?,
        arg_num: Box::new(copy_alg(&lr.arg_num, b)?),
        arg_den: Box::new(copy_alg(&lr.arg_den, b)?),
        num: p.clone(),
        den: Poly::one(),
        guards: Vec::new(),
        invalid: lr.invalid,
    }))))
}

fn copy_quot_num(cover: &mut Cover, item: &Item, neg: bool, b: &mut Budget) -> Result<Item> {
    let raw = match item {
        Item::LinCombo(lc) => {
            let dup = lc.duplicate(b)?;
            return Ok(Item::LinCombo(Box::new(if neg {
                dup.negate(cover, b)?
            } else {
                dup
            })));
        }
        Item::Log(lg) => Item::Log(Box::new(lg.duplicate(b)?)),
        Item::Factored(f) => Item::Factored(Box::new(f.duplicate(b)?)),
        _ => copy_alg(item, b)?,
    };
    if !neg {
        return Ok(raw);
    }
    let neg1 = Q::from(-1);
    match &raw {
        Item::Log(_) => cover.log_binary(op::MUL, &const_alg(neg1), &raw, b),
        Item::Factored(f) => Ok(Item::Factored(Box::new(f.duplicate(b)?.negate()))),
        _ => alg_scale(cover, &raw, &neg1, b),
    }
}

fn extract_factored_quot(
    cover: &mut Cover,
    f: &Factored,
    b: &mut Budget,
) -> Result<Option<LogQuot>> {
    if !f.exact
        || !f.guards.is_empty()
        || !(1..=2).contains(&f.den.len())
        || f.den.iter().chain(&f.num).any(|(_, even)| *even)
    {
        return Ok(None);
    }
    let mut den = Vec::with_capacity(f.den.len());
    for (d, _) in &f.den {
        let Item::Log(lg) = d else {
            return Ok(None);
        };
        let Log::Rat(lr) = lg.as_ref() else {
            return Ok(None);
        };
        if !lr.guards.is_empty() || lr.linear_parts().is_none() {
            return Ok(None);
        }
        den.push(lr.duplicate(b)?);
    }
    f.domain_cuts(cover, b)?;
    let num = if f.sign == 0 {
        const_alg(Q::zero())
    } else if f.num.is_empty() {
        const_alg(Q::from(i64::from(f.sign)))
    } else if f.num.len() == 1 {
        copy_quot_num(cover, &f.num[0].0, f.sign < 0, b)?
    } else {
        let mut num_f = f.duplicate(b)?;
        num_f.den.clear();
        Item::Factored(Box::new(num_f))
    };
    Ok(Some(LogQuot { num, den }))
}

fn extract_log_quot(cover: &mut Cover, item: &Item, b: &mut Budget) -> Result<Option<LogQuot>> {
    match item {
        Item::Log(lg) => match lg.as_ref() {
            Log::Rat(lr) => {
                if let Some((u, c)) = as_recip_log(cover, lr, b)? {
                    lr.domain_cuts(cover, b)?;
                    return Ok(Some(LogQuot {
                        num: const_alg(c),
                        den: vec![u],
                    }));
                }
                if lr.guards.is_empty()
                    && lr.den.degree() == Some(1)
                    && lr.num.degree().unwrap_or(0) <= 1
                {
                    lr.domain_cuts(cover, b)?;
                    let num = lin_log_from_poly(lr, &lr.num, b)?;
                    let den_lr = LogRat {
                        base: lr.base.duplicate(b)?,
                        arg_num: Box::new(copy_alg(&lr.arg_num, b)?),
                        arg_den: Box::new(copy_alg(&lr.arg_den, b)?),
                        num: lr.den.clone(),
                        den: Poly::one(),
                        guards: Vec::new(),
                        invalid: lr.invalid,
                    };
                    return Ok(Some(LogQuot {
                        num,
                        den: vec![den_lr],
                    }));
                }
                Ok(None)
            }
            Log::Prod(lp) => {
                Ok(lp
                    .try_as_log_rat_quotient(cover, b)?
                    .map(|(num, den_lr)| LogQuot {
                        num,
                        den: vec![den_lr],
                    }))
            }
        },
        Item::Factored(f) => extract_factored_quot(cover, f, b),
        Item::Value(_, _) => {
            let Some(c) = plain_const_value(item, b)? else {
                return Ok(None);
            };
            alg_domain_cuts(cover, item, b)?;
            Ok(Some(LogQuot {
                num: const_alg(c),
                den: Vec::new(),
            }))
        }
        _ => Ok(None),
    }
}

fn same_log_den(cover: &mut Cover, a: &LogRat, d: &LogRat, b: &mut Budget) -> Result<bool> {
    let va = Some(Item::Log(Box::new(Log::Rat(a.duplicate(b)?))));
    let vd = Some(Item::Log(Box::new(Log::Rat(d.duplicate(b)?))));
    Ok(trans_proportional_ratio(cover, &va, &vd, b)?.is_some_and(|r| r.is_one()))
}

fn mul_num_by_logs(
    cover: &mut Cover,
    mut num: Item,
    logs: &[&LogRat],
    b: &mut Budget,
) -> Result<Item> {
    for lr in logs {
        let lv = Item::Log(Box::new(Log::Rat(lr.duplicate(b)?)));
        num = match &num {
            Item::Value(_, _) | Item::Log(_) => cover.log_binary(op::MUL, &num, &lv, b)?,
            _ => Item::Factored(Box::new(Factored::combine(op::MUL, &num, &lv, b)?)),
        };
    }
    Ok(num)
}

fn merge_common_den(
    cover: &mut Cover,
    l_den: &[LogRat],
    r_den: &[LogRat],
    b: &mut Budget,
) -> Result<Option<(Vec<LogRat>, Vec<usize>)>> {
    let mut common: Vec<LogRat> = Vec::with_capacity(2);
    for d in l_den {
        common.push(d.duplicate(b)?);
    }
    let mut r_idx = Vec::with_capacity(r_den.len());
    for d in r_den {
        let mut hit = None;
        for (idx, prev) in common.iter().enumerate() {
            if same_log_den(cover, prev, d, b)? {
                hit = Some(idx);
                break;
            }
        }
        if let Some(idx) = hit {
            r_idx.push(idx);
        } else {
            if common.len() >= 2 {
                return Ok(None);
            }
            r_idx.push(common.len());
            common.push(d.duplicate(b)?);
        }
    }
    Ok(Some((common, r_idx)))
}

pub(in crate::lower) fn try_log_quotient_sum(
    cover: &mut Cover,
    op_name: &str,
    a: &Item,
    d: &Item,
    b: &mut Budget,
) -> Result<Option<Item>> {
    if !matches!(op_name, op::ADD | op::SUB) {
        return Ok(None);
    }
    let (Some(ql), Some(qr)) = (
        extract_log_quot(cover, a, b)?,
        extract_log_quot(cover, d, b)?,
    ) else {
        return Ok(None);
    };
    if ql.den.is_empty() && qr.den.is_empty() {
        return Ok(None);
    }
    let Some((common, r_in_common)) = merge_common_den(cover, &ql.den, &qr.den, b)? else {
        return Ok(None);
    };
    let miss_l: Vec<&LogRat> = common[ql.den.len()..].iter().collect();
    let miss_r: Vec<&LogRat> = common
        .iter()
        .enumerate()
        .filter(|(idx, _)| !r_in_common.contains(idx))
        .map(|(_, d)| d)
        .collect();
    let lhs_n = mul_num_by_logs(cover, ql.num, &miss_l, b)?;
    let rhs_n = mul_num_by_logs(cover, qr.num, &miss_r, b)?;
    let Ok(num_sum) = LinCombo::combine(cover, op_name, &lhs_n, &rhs_n, b) else {
        return Ok(None);
    };
    let mut acc = num_sum;
    for d_lr in common {
        let dv = Item::Log(Box::new(Log::Rat(d_lr)));
        acc = Item::Factored(Box::new(Factored::combine(op::DIV, &acc, &dv, b)?));
    }
    Ok(Some(acc))
}
