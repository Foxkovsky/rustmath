//! Reduce products of rational powers, or two groups of logarithms, to a
//! single order cut. Only the producer has to discover the coordinate.

use super::exp_log_ext::lcm_i64;
use super::exp_subst_common::{eval_const_rat, prime_terms, rat_prime_vec};
use super::ineq_trans_cmp::{flatten_add_signed, scaled_log_term};
use super::kernels::KernelOutcome;
use super::poly_extract::rat_expr;
use crate::ast::{
    Bound, CalcKind, CalcLine, Confidence, Expr, Interval, RealOrderProof, RelOp, StepDetail,
    SymbolId,
};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;
use std::collections::BTreeMap;

pub(super) struct Cut {
    multiplier: i32,
    base: Rat,
    value: Rat,
}

impl Cut {
    pub(super) fn level(&self) -> Expr {
        Expr::log(rat_expr(&self.value), rat_expr(&self.base))
    }

    fn radius(&self, n: i64) -> Option<Expr> {
        if self.value.is_one() {
            return Some(Expr::int(0));
        }
        if n == 1 {
            return Some(self.level());
        }
        let log = if self.value < Rat::one() {
            Expr::log(
                rat_expr(&Rat::one().checked_div(&self.value).ok()?),
                rat_expr(&self.base),
            )
        } else {
            self.level()
        };
        Some(Expr::root(Expr::int(n), log))
    }

    fn direction(&self, op: RelOp) -> RelOp {
        op.converse_if(self.multiplier < 0)
    }
}

/// Solve ∏ b_i^(a_i y + c_i) = 1. Clearing denominators is order
/// preserving until we orient the combined base to be greater than one.
pub(super) fn threshold(terms: &[(Rat, Rat, Rat)]) -> Option<Cut> {
    let d = terms.iter().try_fold(1, |d, (_, a, c)| {
        let d = lcm_i64(d, a.denom().to_i64()?)?;
        lcm_i64(d, c.denom().to_i64()?).filter(|d| *d <= 16)
    })?;
    let int = |r: &Rat| {
        let scaled = r.checked_mul(&Rat::from_i64(d)).ok()?;
        i32::try_from(scaled.numer().to_i64()?).ok()
    };
    let (mut base, mut value) = (Rat::one(), Rat::one());
    for (b, a, c) in terms {
        if !b.is_positive() {
            return None;
        }
        base = base.checked_mul(&b.checked_pow(int(a)?).ok()?).ok()?;
        value = value.checked_div(&b.checked_pow(int(c)?).ok()?).ok()?;
    }
    let mut multiplier = i32::try_from(d).ok()?;
    if base.is_one() {
        return None;
    }
    if base < Rat::one() {
        multiplier = -multiplier;
        base = Rat::one().checked_div(&base).ok()?;
        value = Rat::one().checked_div(&value).ok()?;
    }
    Some(Cut {
        multiplier,
        base,
        value,
    })
}

struct Reduction {
    cut: Cut,
    coordinate: Expr,
    intervals: Vec<Interval>,
}

fn powers(l: &Expr, r: &Expr, var: &SymbolId, op: RelOp) -> Option<Reduction> {
    let terms = prime_terms(l, r)?
        .into_iter()
        .map(|(p, terms)| {
            Some((
                Rat::from_i64(p),
                UniPoly::from_expr(&Expr::add(terms), var).ok()??,
            ))
        })
        .collect::<Option<Vec<_>>>()?;
    let (_, top) = terms.iter().max_by_key(|(_, p)| p.degree())?;
    let n = top.degree().filter(|&n| n > 0)?;
    let degree = i64::try_from(n).ok()?;
    let mut coordinate = Expr::Symbol(var.clone());
    let mut h = Rat::zero();
    if n > 1 {
        let slope = top.coeff(n).checked_mul(&Rat::from_i64(degree)).ok()?;
        h = top.coeff(n - 1).neg_val().checked_div(&slope).ok()?;
        if !h.is_zero() {
            coordinate = Expr::add(vec![coordinate, rat_expr(&h.neg_val())]);
        }
        coordinate = Expr::pow(coordinate, Expr::int(degree));
    }
    let u = UniPoly::from_expr(&coordinate, var).ok()??;
    let factors = terms
        .into_iter()
        .map(|(prime, p)| {
            let a = p.coeff(n);
            let b = p.checked_sub(&u.checked_scale(&a).ok()?).ok()?;
            (b.degree().unwrap_or(0) == 0).then(|| (prime, a, b.coeff(0)))
        })
        .collect::<Option<Vec<_>>>()?;
    let cut = threshold(&factors)?;
    rat_prime_vec(&cut.base)?;
    rat_prime_vec(&cut.value)?;
    let intervals = preimage(&cut, degree, &h, cut.direction(op))?;
    Some(Reduction {
        cut,
        coordinate,
        intervals,
    })
}

fn preimage(cut: &Cut, n: i64, h: &Rat, op: RelOp) -> Option<Vec<Interval>> {
    let less = matches!(op, RelOp::Lt | RelOp::Le);
    let inclusive = matches!(op, RelOp::Le | RelOp::Ge);
    let interval = |a, b| Interval::new(a, b).ok();
    let even = n % 2 == 0;
    let negative = cut.value < Rat::one();
    if even && (negative || (cut.value.is_one() && less != inclusive)) {
        return Some(if less {
            vec![]
        } else {
            vec![Interval::all_reals()]
        });
    }
    let radius = cut.radius(n)?;
    let end = |minus: bool| {
        let delta = if minus {
            Expr::mul(vec![Expr::int(-1), radius.clone()])
        } else {
            radius.clone()
        };
        let x = if cut.value.is_one() {
            rat_expr(h)
        } else if h.is_zero() {
            delta
        } else {
            Expr::add(vec![rat_expr(h), delta])
        };
        if inclusive {
            Bound::closed(x)
        } else {
            Bound::open(x)
        }
    };
    if even {
        if less {
            return Some(vec![interval(end(true), end(false))?]);
        }
        return Some(vec![
            interval(Bound::neg_inf(), end(true))?,
            interval(end(false), Bound::pos_inf())?,
        ]);
    }
    let edge = end(negative && n > 1);
    Some(vec![if less {
        interval(Bound::neg_inf(), edge)?
    } else {
        interval(edge, Bound::pos_inf())?
    }])
}

// y = log_g x. On x > 0, multiply p log_g x + q log_h x + d by ln h > 0.
// The resulting expression is (p y + d) ln h + q y ln g.
fn logs(l: &Expr, r: &Expr, var: &SymbolId, op: RelOp) -> Option<Reduction> {
    let x = Expr::Symbol(var.clone());
    let mut terms = Vec::new();
    flatten_add_signed(l, 1, &mut terms);
    flatten_add_signed(r, -1, &mut terms);
    let mut groups = BTreeMap::new();
    let mut d = Rat::zero();
    for (side, term) in terms {
        let signed = |r: Rat| if side < 0 { r.neg_val() } else { r };
        if term.free_symbols().is_empty() {
            d = d.checked_add(&signed(eval_const_rat(term)?)).ok()?;
            continue;
        }
        let (mut k, arg, b) = scaled_log_term(term)?;
        let mut b = eval_const_rat(&b)?;
        if arg != x || !b.is_positive() || b.is_one() {
            return None;
        }
        if b < Rat::one() {
            k = k.neg_val();
            b = Rat::one().checked_div(&b).ok()?;
        }
        let v = groups.entry(b).or_insert_with(Rat::zero);
        *v = v.checked_add(&signed(k)).ok()?;
    }
    let mut groups = groups.into_iter();
    let (g, p) = groups.next()?;
    let (h, q) = groups.next()?;
    if groups.next().is_some() {
        return None;
    }
    let cut = threshold(&[(h, p, d), (g.clone(), q, Rat::zero())])?;
    let coordinate = Expr::log(x, rat_expr(&g));
    let end = Expr::pow(rat_expr(&g), cut.level());
    let intervals =
        super::ineq_trans::linear_log_intervals(true, cut.direction(op), Expr::int(0), end).ok()?;
    Some(Reduction {
        cut,
        coordinate,
        intervals,
    })
}

pub(super) fn solve(current: &Expr, problem: &Expr, var: &SymbolId) -> Option<KernelOutcome> {
    let (op, l, r) = super::ineq_extra::relation(problem)?;
    if !matches!(op, RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge) {
        return None;
    }
    let Reduction {
        cut,
        coordinate,
        intervals,
    } = powers(l, r, var, op).or_else(|| logs(l, r, var, op))?;
    let proof = RealOrderProof::LogCut {
        multiplier: cut.multiplier,
    };
    let detail = StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(Expr::pow(rat_expr(&cut.base), cut.level())),
        var: None,
        formula: None,
        chain: vec![rat_expr(&cut.value)],
        confidence: Confidence::Proved,
    }]);
    let mut out =
        super::ineq_real::finish_order(current, problem, var, intervals, proof, Some(detail))
            .ok()??;
    out.step.after = Expr::rel(cut.direction(op), coordinate, cut.level());
    Some(out)
}
