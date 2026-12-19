//! Re-expand the factors; uniqueness of an exponential root follows from strict increase.
use super::{
    Answer, BTreeSet, BaseSet, Completeness, Expr, Q, Rat, RelOp, SymbolId, VerificationContext,
    interval_scan,
};
use crate::poly::unipoly::mixed::{Mixed, parse};

fn power(e: &Expr, x: &SymbolId, b: &Rat) -> bool {
    *e == Expr::pow(Q::from_rat(b).to_expr(), Expr::Symbol(x.clone()))
}

fn roots(m: Mixed, x: &SymbolId, e: &Expr) -> Option<BTreeSet<Expr>> {
    let Expr::Rel(RelOp::Eq, l, r) = e else {
        return None;
    };
    let mut set = BTreeSet::new();
    let k = match m {
        Mixed::Product(a, b, base) => {
            let Expr::Mul(items) = l.as_ref() else {
                return None;
            };
            let [factor, Expr::Add(terms)] = items.as_slice() else {
                return None;
            };
            let [exp, offset] = terms.as_slice() else {
                return None;
            };
            let q = super::super::exact_eval::constant_rational(offset)?;
            if **r != Expr::int(0)
                || *factor != a.to_expr(x)
                || !power(exp, x, &base)
                || *offset != Q::from_rat(&q).to_expr()
                || a.checked_scale(&q).ok()? != b
                || base <= Rat::one()
            {
                return None;
            }
            for v in interval_scan::roots_of(&a)? {
                set.insert(v.to_expr());
            }
            (-16..=16).find(|&k| base.checked_pow(k).ok() == Some(q.neg_val()))?
        }
        Mixed::Sum(base, target) => {
            let Expr::Add(items) = l.as_ref() else {
                return None;
            };
            let [u, v] = items.as_slice() else {
                return None;
            };
            let ten = Rat::from_i64(10);
            if base <= Rat::one()
                || !power(u, x, &ten)
                || !power(v, x, &ten.checked_mul(&base).ok()?)
                || **r != Q::from_rat(&target).to_expr()
            {
                return None;
            }
            // 10^x(1+b^x) is strictly increasing on the entire real line.
            (-16..=16).find(|&k| {
                base.checked_pow(k)
                    .and_then(|b| b.checked_add(&Rat::one()))
                    .and_then(|s| s.checked_mul(&ten.checked_pow(k)?))
                    .ok()
                    .as_ref()
                    == Some(&target)
            })?
        }
    };
    set.insert(Expr::int(i64::from(k)));
    Some(set)
}

pub(super) fn check(
    ctx: &VerificationContext<'_>,
    e: &Expr,
    answer: Option<&Answer>,
) -> Option<bool> {
    let x = ctx.target_var?;
    let m = parse(ctx.original_problem, x)?;
    if ctx.active_domain.base_set != BaseSet::Real || !super::domain(ctx, e) {
        return Some(false);
    }
    let Some(mut expected) = roots(m, x, e) else {
        return Some(false);
    };
    Some(match answer {
        None => true,
        Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }) => {
            roots.len() == expected.len()
                && roots
                    .iter()
                    .all(|v| v.multiplicity == 1 && expected.remove(&v.expr))
        }
        _ => false,
    })
}
