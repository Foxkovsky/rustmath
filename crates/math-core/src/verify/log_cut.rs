//! Replay a proposed logarithmic cut without discovering a common coordinate.

use super::exact_eval::as_rat;
use super::exp_subst_common::prime_terms_by;
use super::exp_subst_eval::rat_expr;
use super::ineq_trans_verify::{build_expected, flatten_signed, scaled_log_by};
use super::interval_scan::rel_parts;
use crate::ast::{
    Bound, CalcKind, Confidence, Expr, FuncKind, Interval, RelOp, Step, StepDetail, SymbolId,
};
use crate::num::Rat;
use crate::poly::unipoly::{UniPoly, coordinate::needs_zero_power_guard};

struct Cut<'a> {
    base: Rat,
    value: Rat,
    level: &'a Expr,
    op: RelOp,
    multiplier: i32,
}

fn log(e: &Expr) -> Option<(&Expr, Rat)> {
    let Expr::Func(FuncKind::Log, args) = e else {
        return None;
    };
    let [x, b] = args.as_slice() else { return None };
    let base = as_rat(b)?;
    (base > Rat::one()).then_some((x, base))
}

fn cut(step: &Step, multiplier: i32, original: RelOp) -> Option<(&Expr, Cut<'_>)> {
    let (op, y, level) = rel_parts(&step.after)?;
    if multiplier == 0
        || multiplier.unsigned_abs() > 16
        || !matches!(op, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge)
        || op != original.converse_if(multiplier < 0)
    {
        return None;
    }
    let (c, base) = log(level)?;
    let value = as_rat(c).filter(Rat::is_positive)?;
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        return None;
    };
    let [line] = lines.as_slice() else {
        return None;
    };
    if line.kind != CalcKind::ExprChain
        || line.confidence != Confidence::Proved
        || line.lhs != Some(Expr::pow(rat_expr(&base), level.clone()))
        || line.var.is_some()
        || line.formula.is_some()
        || line.chain.as_slice() != [c.clone()]
    {
        return None;
    }
    Some((
        y,
        Cut {
            base,
            value,
            level,
            op,
            multiplier,
        },
    ))
}

pub(super) fn check(var: &SymbolId, step: &Step, s: i32, submitted: &[Interval]) -> Option<()> {
    let (op, l, r) = rel_parts(&step.before)?;
    let (y, cut) = cut(step, s, op)?;
    if needs_zero_power_guard(&step.before) {
        return None;
    }
    if let Some((x, g)) = log(y) {
        if *x != Expr::Symbol(var.clone()) {
            return None;
        }
        log_identity(&cut, l, r, x, &g)?;
        let end = Expr::pow(rat_expr(&g), cut.level.clone());
        return matches_bounds(submitted, &build_expected(true, cut.op, Expr::int(0), end));
    }
    let (h, n) = coordinate(y, var)?;
    // Prove (L/R)^s C / B^y = 1 coefficient by coefficient for every prime.
    // Only positive literals may terminate the recursion. Even on a unit
    // base every exponent must be a total polynomial in the target.
    let product = |e: &Expr, k| Expr::mul(vec![Expr::pow(e.clone(), Expr::int(i64::from(s))), k]);
    let lhs = product(l, rat_expr(&cut.value));
    let rhs = product(r, Expr::pow(rat_expr(&cut.base), y.clone()));
    let poly = |e: &Expr| UniPoly::from_expr(e, var).ok().flatten();
    let terms = prime_terms_by(&lhs, &rhs, |e| poly(e).is_some(), as_rat)?;
    for v in terms.into_values() {
        if !poly(&Expr::add(v))?.is_zero() {
            return None;
        }
    }
    preimage(&cut, &h, n, submitted)
}

fn coordinate(y: &Expr, var: &SymbolId) -> Option<(Rat, i64)> {
    let x = Expr::Symbol(var.clone());
    if *y == x {
        return Some((Rat::zero(), 1));
    }
    let Expr::Pow(base, e) = y else { return None };
    let Expr::Int(n) = e.as_ref() else {
        return None;
    };
    let n = n.to_i64().filter(|n| (2..=8).contains(n))?;
    if **base == x {
        return Some((Rat::zero(), n));
    }
    let Expr::Add(v) = base.as_ref() else {
        return None;
    };
    let [first, c] = v.as_slice() else {
        return None;
    };
    let h = as_rat(c)?.neg_val();
    (*first == x).then_some((h, n))
}

fn matches_bounds(submitted: &[Interval], pairs: &[(Bound, Bound)]) -> Option<()> {
    (submitted.len() == pairs.len()
        && submitted
            .iter()
            .zip(pairs)
            .all(|(i, (a, b))| i.lower() == a && i.upper() == b))
    .then_some(())
}

fn preimage(cut: &Cut<'_>, h: &Rat, n: i64, submitted: &[Interval]) -> Option<()> {
    let below = matches!(cut.op, RelOp::Lt | RelOp::Le);
    let even = n % 2 == 0;
    let negative = cut.value < Rat::one();
    if even && cut.value <= Rat::one() {
        match (cut.op, negative) {
            (RelOp::Lt, _) | (RelOp::Le, true) => return submitted.is_empty().then_some(()),
            (RelOp::Ge, _) | (RelOp::Gt, true) => {
                return (submitted == [Interval::all_reals()]).then_some(());
            }
            (RelOp::Le, false) => {
                return (submitted == [Interval::point(rat_expr(h))]).then_some(());
            }
            _ => {}
        }
    }
    let root = if n == 1 {
        cut.level.clone()
    } else {
        let v = if negative {
            Rat::one().checked_div(&cut.value).ok()?
        } else {
            cut.value.clone()
        };
        Expr::root(Expr::int(n), Expr::log(rat_expr(&v), rat_expr(&cut.base)))
    };
    let bound = |left: bool| {
        let term = if left {
            Expr::mul(vec![Expr::int(-1), root.clone()])
        } else {
            root.clone()
        };
        let end = if cut.value.is_one() {
            rat_expr(h)
        } else if !h.is_zero() {
            Expr::add(vec![rat_expr(h), term])
        } else {
            term
        };
        match cut.op {
            RelOp::Le | RelOp::Ge => Bound::closed(end),
            _ => Bound::open(end),
        }
    };
    let (low, high) = (Bound::neg_inf(), Bound::pos_inf());
    let edge = bound(negative && n > 1);
    match (even, below) {
        (false, true) => matches_bounds(submitted, &[(low, edge)]),
        (false, false) => matches_bounds(submitted, &[(edge, high)]),
        (true, true) => matches_bounds(submitted, &[(bound(true), bound(false))]),
        (true, false) => matches_bounds(submitted, &[(low, bound(true)), (bound(false), high)]),
    }
}

// Read only literal arithmetic here. A cancellation in a more general
// constant evaluator could otherwise hide a variable or a domain hole.
fn rational(e: &Expr) -> Option<Rat> {
    match e {
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(Rat::one(), |a, b| a.checked_mul(&rational(b)?).ok()),
        Expr::Add(xs) => xs
            .iter()
            .try_fold(Rat::zero(), |a, b| a.checked_add(&rational(b)?).ok()),
        Expr::Pow(b, k) => {
            let Expr::Int(k) = k.as_ref() else {
                return None;
            };
            rational(b)?
                .checked_pow(i32::try_from(k.to_i64()?).ok()?)
                .ok()
        }
        _ => as_rat(e),
    }
}

fn log_identity(cut: &Cut<'_>, l: &Expr, r: &Expr, x: &Expr, g: &Rat) -> Option<()> {
    let mut terms = Vec::new();
    flatten_signed(l, 1, &mut terms);
    flatten_signed(r, -1, &mut terms);
    let (mut h, mut p, mut q, mut d) = (None, Rat::zero(), Rat::zero(), Rat::zero());
    for (side, term) in terms {
        let m = Rat::from_i64(i64::from(side) * i64::from(cut.multiplier));
        if let Some(c) = rational(term) {
            d = d.checked_sub(&m.checked_mul(&c).ok()?).ok()?;
            continue;
        }
        let (k, arg, b) = scaled_log_by(term, rational)?;
        let mut b = rational(&b)?;
        if arg != *x || !b.is_positive() || b.is_one() {
            return None;
        }
        let mut coeff = m.checked_mul(&k).ok()?;
        if b < Rat::one() {
            coeff = coeff.neg_val();
            b = Rat::one().checked_div(&b).ok()?;
        }
        if &b == g {
            p = p.checked_add(&coeff).ok()?;
        } else {
            if h.get_or_insert(b.clone()) != &b {
                return None;
            }
            q = q.checked_add(&coeff).ok()?;
        }
    }
    // ln(h) is strictly positive. Multiply the original signed difference
    // by s ln(h) to get y ln(B) − ln(C), with y = log_g x.
    let h = h?;
    let exp = |b: &Rat, k: Rat| {
        if !k.is_integer() {
            return None;
        }
        b.checked_pow(i32::try_from(k.numer().to_i64()?).ok()?).ok()
    };
    (exp(&h, p)?.checked_mul(&exp(g, q)?).ok()? == cut.base && exp(&h, d)? == cut.value)
        .then_some(())
}
