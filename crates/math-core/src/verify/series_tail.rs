//! Recheck the comparison hypotheses and sum identities on the original index range.
use super::{
    ConvergenceVerdict as V, Expr, Rat, SeriesConvergence, SeriesTestKind as T, Step, SumParts,
    int_value, rows,
};
use crate::ast::MathConst;
use crate::poly::unipoly::series::{Tail, parse};

pub(super) fn check(p: &SumParts, step: &Step, s: &SeriesConvergence) -> Option<bool> {
    let tail = parse(&p.body, &p.var)?;
    let m = int_value(&p.lower)?;
    let (test, converges) = match &tail {
        Tail::Exponential | Tail::Pair(..) if m == 0 => {
            if !sum_identity(&tail, s.sum.as_ref()?) {
                return None;
            }
            (T::Geometric, true)
        }
        _ if m <= 0 || s.sum.is_some() => return None,
        Tail::RootPower(a) if a > &Rat::zero() => (T::NthTermDivergence, false),
        Tail::Euler(k) if k.is_positive() => {
            let (lo, hi) = super::super::rat_interval::rat_interval(&Expr::Const(MathConst::E), 0)?;
            if k >= &lo && k <= &hi {
                return None;
            }
            (T::RootTest, k > &hi)
        }
        Tail::ShiftedExp(c, r, b)
            if c.is_positive() && r > &Rat::one() && (1..=64).contains(&m) =>
        {
            if !shifted_exp_nonzero_tail(r, b, m) {
                return None;
            }
            (T::LimitComparison, true)
        }
        Tail::Power(poly, _) | Tail::Weighted(_, poly) => {
            let d = poly.degree()?;
            if !poly.coeff(d).is_one() || (0..d).any(|i| poly.coeff(i).is_negative()) {
                return None;
            }
            let exponent = match &tail {
                Tail::Power(_, q) if q.is_positive() => q.clone(),
                Tail::Weighted(..) if d != 0 => Rat::one(),
                _ => return None,
            };
            let order = (0..d).try_fold(Rat::zero(), |a, _| a.checked_add(&exponent).ok())?;
            (T::LimitComparison, order > Rat::one())
        }
        Tail::SqrtDifference | Tail::LogDifference if m == 1 => (T::Telescoping, false),
        _ => return None,
    };
    let (first, last) = tail.rows(&p.var, m, s.sum.as_ref())?;
    Some(
        s.test == test
            && s.verdict
                == if converges {
                    V::ConvergesAbsolutely
                } else {
                    V::Diverges
                }
            && rows(step, &first, &last),
    )
}
fn sum_identity(t: &Tail, s: &Expr) -> bool {
    match t {
        Tail::Pair(a, b) if a > &Rat::one() && b > &Rat::one() => {
            let part = |k: &Rat| {
                Rat::one()
                    .checked_div(
                        &Rat::one()
                            .checked_sub(&Rat::one().checked_div(k).ok()?)
                            .ok()?,
                    )
                    .ok()
            };
            part(a)
                .zip(part(b))
                .and_then(|(x, y)| x.checked_add(&y).ok())
                .is_some_and(|q| super::super::exact_eval::constant_rational(s) == Some(q))
        }
        Tail::Exponential => {
            let e = Expr::Const(MathConst::E);
            let factor = Expr::add(vec![e.clone(), Expr::int(-1)]);
            *s == Expr::mul(vec![e, Expr::pow(factor, Expr::int(-1))])
        }
        _ => false,
    }
}

fn shifted_exp_nonzero_tail(r: &Rat, b: &Rat, m: i64) -> bool {
    let Some(mut cur) = (0..m).try_fold(Rat::one(), |a, _| a.checked_mul(r).ok()) else {
        return false;
    };
    for _ in 0..=64 {
        let Ok(sum) = cur.checked_add(b) else {
            return false;
        };
        if sum.is_zero() {
            return false;
        }
        if sum.is_positive() {
            return true;
        }
        let Ok(next) = cur.checked_mul(r) else {
            return false;
        };
        cur = next;
    }
    false
}
