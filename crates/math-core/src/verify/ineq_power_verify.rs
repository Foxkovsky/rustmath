//! Independent TCB verifier for binomial (`a*x^n + c op 0`) and trinomial
//! (`a*x^(2n) + b*x^n + c op 0`) higher-degree power polynomial inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Bound, Endpoint, Expr, Interval, RelOp, SymbolId, VerifyFailure};
use crate::num::{Int, Rat};

use super::interval_scan::rel_parts;
use super::obligations::VerificationContext;
use super::trig_equiv;

const MAX_BINOMIAL_DEGREE: u32 = 16;
const MAX_TRINOMIAL_HALF_DEGREE: u32 = 12;

enum PowerForm {
    Binomial { n: u32, a: Rat, c: Rat },
    Trinomial { n: u32, a: Rat, b: Rat, c: Rat },
}

#[derive(Clone)]
struct ExactRoot {
    sign: i8,
    abs_rad: Rat,
    expr: Expr,
    even_mult: bool,
}

impl ExactRoot {
    fn cmp_exact(&self, other: &Self) -> Ordering {
        self.sign.cmp(&other.sign).then_with(|| match self.sign {
            -1 => other.abs_rad.cmp(&self.abs_rad),
            0 => Ordering::Equal,
            _ => self.abs_rad.cmp(&other.abs_rad),
        })
    }
}

/// Independently verifies higher-degree binomial/trinomial power polynomial inequalities
/// whose endpoints involve exact `n`-th roots beyond `QuadSurd` or degree `> 8`.
pub(super) fn check_power_poly(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let (deg, form) = classify_expr(left, right, var)?;
    let (lead_pos, roots) = exact_roots(&form)?;
    let has_higher_root = deg > 8
        || roots.iter().any(|r| {
            crate::canon::surd::QuadSurd::try_from_expr(&r.expr)
                .ok()
                .flatten()
                .is_none()
        });
    if !has_higher_root {
        return None;
    }
    let expected = build_expected(op, lead_pos, &roots)?;
    let matched = expected.len() == claimed.len()
        && expected
            .iter()
            .zip(claimed)
            .all(|(exp, got)| interval_matches(exp, got));
    Some((!matched).then_some(VerifyFailure::IntervalSignMismatch))
}

fn add_sparse(out: &mut BTreeMap<u32, Rat>, deg: u32, val: &Rat) -> Option<()> {
    let next = match out.get(&deg) {
        Some(prev) => prev.checked_add(val).ok()?,
        None => val.clone(),
    };
    if next.is_zero() {
        out.remove(&deg);
    } else {
        out.insert(deg, next);
    }
    Some(())
}

fn collect_sparse(
    expr: &Expr,
    var: &SymbolId,
    scale: &Rat,
    out: &mut BTreeMap<u32, Rat>,
) -> Option<()> {
    match expr {
        Expr::Int(v) => add_sparse(out, 0, &scale.checked_mul(&Rat::from_int(v.clone())).ok()?),
        Expr::Rat(r) => add_sparse(out, 0, &scale.checked_mul(r).ok()?),
        Expr::Symbol(s) if s == var => add_sparse(out, 1, scale),
        Expr::Add(items) => {
            for item in items {
                collect_sparse(item, var, scale, out)?;
            }
            Some(())
        }
        Expr::Pow(base, exp) if **base == Expr::Symbol(var.clone()) => {
            let Expr::Int(k) = exp.as_ref() else {
                return None;
            };
            let deg = u32::try_from(k.to_i64()?).ok().filter(|&d| d <= 24)?;
            add_sparse(out, deg, scale)
        }
        Expr::Mul(items) => {
            let (mut coeff, mut deg) = (scale.clone(), 0u32);
            collect_mul_factors(items, var, &mut coeff, &mut deg)?;
            (deg <= 24).then(|| add_sparse(out, deg, &coeff)).flatten()
        }
        _ => None,
    }
}

fn collect_mul_factors(
    items: &[Expr],
    var: &SymbolId,
    coeff: &mut Rat,
    deg: &mut u32,
) -> Option<()> {
    for item in items {
        match item {
            Expr::Int(v) => *coeff = coeff.checked_mul(&Rat::from_int(v.clone())).ok()?,
            Expr::Rat(r) => *coeff = coeff.checked_mul(r).ok()?,
            Expr::Symbol(s) if s == var => *deg = deg.checked_add(1)?,
            Expr::Pow(base, exp) if **base == Expr::Symbol(var.clone()) => {
                let Expr::Int(k) = exp.as_ref() else {
                    return None;
                };
                *deg = deg.checked_add(u32::try_from(k.to_i64()?).ok()?)?;
            }
            Expr::Mul(nested) => collect_mul_factors(nested, var, coeff, deg)?,
            _ => return None,
        }
    }
    Some(())
}

fn classify_expr(left: &Expr, right: &Expr, var: &SymbolId) -> Option<(u32, PowerForm)> {
    let mut terms = BTreeMap::new();
    collect_sparse(left, var, &Rat::one(), &mut terms)?;
    collect_sparse(right, var, &Rat::from_i64(-1), &mut terms)?;
    let nonzero: Vec<(u32, Rat)> = terms.into_iter().collect();
    let form = match nonzero.as_slice() {
        [(0, c), (n, a)] if (3..=MAX_BINOMIAL_DEGREE).contains(n) => PowerForm::Binomial {
            n: *n,
            a: a.clone(),
            c: c.clone(),
        },
        [(0, c), (n, b), (m, a)] if *m == 2 * *n && (2..=MAX_TRINOMIAL_HALF_DEGREE).contains(n) => {
            PowerForm::Trinomial {
                n: *n,
                a: a.clone(),
                b: b.clone(),
                c: c.clone(),
            }
        }
        [(n, b), (m, a)] if *m == 2 * *n && (2..=MAX_TRINOMIAL_HALF_DEGREE).contains(n) => {
            PowerForm::Trinomial {
                n: *n,
                a: a.clone(),
                b: b.clone(),
                c: Rat::zero(),
            }
        }
        _ => return None,
    };
    let deg = nonzero.last().map(|(d, _)| *d)?;
    Some((deg, form))
}

fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

fn exact_nth_root_int(value: &Int, degree: u32) -> Option<Int> {
    if value.is_zero() || value.is_one() {
        return Some(value.clone());
    }
    let two = Int::from_i64(2);
    let mut lo = Int::one();
    let mut hi = value.clone();
    while lo <= hi {
        let mid = lo.checked_add(&hi).ok()?.checked_div_euclid(&two).ok()?;
        let pow = mid.checked_pow(degree).ok()?;
        match pow.cmp(value) {
            Ordering::Equal => return Some(mid),
            Ordering::Less => lo = mid.checked_add(&Int::one()).ok()?,
            Ordering::Greater => hi = mid.checked_sub(&Int::one()).ok()?,
        }
    }
    None
}

pub(super) fn exact_nth_root_rat(value: &Rat, degree: u32) -> Option<Rat> {
    let neg = value.is_negative();
    if neg && degree.is_multiple_of(2) {
        return None;
    }
    let rn = exact_nth_root_int(&value.numer().abs(), degree)?;
    let rd = exact_nth_root_int(&value.denom(), degree)?;
    let root = Rat::new(rn, rd).ok()?;
    Some(if neg { root.neg_val() } else { root })
}

fn root_expr(n: u32, r: &Rat) -> Option<Expr> {
    if r.is_zero() {
        return Some(Expr::int(0));
    }
    if let Some(exact) = exact_nth_root_rat(r, n) {
        return Some(rat_expr(&exact));
    }
    if r.is_negative() {
        let pos = Expr::root(Expr::int(i64::from(n)), rat_expr(&r.neg_val()));
        return Some(Expr::mul(vec![Expr::int(-1), pos]));
    }
    Some(Expr::root(Expr::int(i64::from(n)), rat_expr(r)))
}

fn push_t_roots(n: u32, t: &Rat, double_t: bool, out: &mut Vec<ExactRoot>) -> Option<()> {
    if t.is_zero() {
        out.push(ExactRoot {
            sign: 0,
            abs_rad: Rat::zero(),
            expr: Expr::int(0),
            even_mult: double_t || n.is_multiple_of(2),
        });
        return Some(());
    }
    if n.is_multiple_of(2) {
        if t.is_negative() {
            return Some(());
        }
        let pos = root_expr(n, t)?;
        let neg = Expr::mul(vec![Expr::int(-1), pos.clone()]);
        out.push(ExactRoot {
            sign: -1,
            abs_rad: t.clone(),
            expr: neg,
            even_mult: double_t,
        });
        out.push(ExactRoot {
            sign: 1,
            abs_rad: t.clone(),
            expr: pos,
            even_mult: double_t,
        });
    } else {
        let sign = if t.is_negative() { -1 } else { 1 };
        let abs_rad = if t.is_negative() {
            t.neg_val()
        } else {
            t.clone()
        };
        out.push(ExactRoot {
            sign,
            abs_rad,
            expr: root_expr(n, t)?,
            even_mult: double_t,
        });
    }
    Some(())
}

fn exact_roots(form: &PowerForm) -> Option<(bool, Vec<ExactRoot>)> {
    match form {
        PowerForm::Binomial { n, a, c } => {
            let t = c.neg_val().checked_div(a).ok()?;
            let mut roots = Vec::new();
            push_t_roots(*n, &t, false, &mut roots)?;
            roots.sort_by(ExactRoot::cmp_exact);
            Some((a.is_positive(), roots))
        }
        PowerForm::Trinomial { n, a, b, c } => {
            let disc = b
                .checked_pow(2)
                .ok()?
                .checked_sub(&Rat::from_i64(4).checked_mul(a).ok()?.checked_mul(c).ok()?)
                .ok()?;
            if disc.is_negative() {
                return Some((a.is_positive(), Vec::new()));
            }
            let sqrt_d = exact_nth_root_rat(&disc, 2)?;
            let two_a = Rat::from_i64(2).checked_mul(a).ok()?;
            let mut t1 = b
                .neg_val()
                .checked_sub(&sqrt_d)
                .ok()?
                .checked_div(&two_a)
                .ok()?;
            let mut t2 = b
                .neg_val()
                .checked_add(&sqrt_d)
                .ok()?
                .checked_div(&two_a)
                .ok()?;
            if t1 > t2 {
                core::mem::swap(&mut t1, &mut t2);
            }
            let mut roots = Vec::new();
            if t1 == t2 {
                push_t_roots(*n, &t1, true, &mut roots)?;
            } else {
                push_t_roots(*n, &t1, false, &mut roots)?;
                push_t_roots(*n, &t2, false, &mut roots)?;
            }
            roots.sort_by(ExactRoot::cmp_exact);
            Some((a.is_positive(), roots))
        }
    }
}

fn sign_matches(op: RelOp, sign: i8) -> bool {
    match op {
        RelOp::Lt => sign < 0,
        RelOp::Le => sign <= 0,
        RelOp::Gt => sign > 0,
        RelOp::Ge => sign >= 0,
        RelOp::Eq => sign == 0,
        RelOp::Neq => sign != 0,
    }
}

fn build_expected(op: RelOp, lead_pos: bool, roots: &[ExactRoot]) -> Option<Vec<Interval>> {
    let lead_sign: i8 = if lead_pos { 1 } else { -1 };
    let include_zero = matches!(op, RelOp::Le | RelOp::Ge);
    let k = roots.len();
    let mut raw: Vec<Interval> = Vec::new();
    for cell in 0..=k {
        let mut sign = lead_sign;
        for r in &roots[cell..] {
            if !r.even_mult {
                sign = -sign;
            }
        }
        if sign_matches(op, sign) {
            let lower = if cell == 0 {
                Bound::neg_inf()
            } else {
                Bound::open(roots[cell - 1].expr.clone())
            };
            let upper = if cell == k {
                Bound::pos_inf()
            } else {
                Bound::open(roots[cell].expr.clone())
            };
            push_coalesced(&mut raw, Interval::new(lower, upper).ok()?)?;
        }
        if cell < k && include_zero {
            let e = roots[cell].expr.clone();
            push_coalesced(
                &mut raw,
                Interval::new(Bound::closed(e.clone()), Bound::closed(e)).ok()?,
            )?;
        }
    }
    Some(raw)
}

fn push_coalesced(out: &mut Vec<Interval>, next: Interval) -> Option<()> {
    if let Some(prev) = out.last_mut()
        && prev.upper().endpoint() == next.lower().endpoint()
        && (prev.upper().is_inclusive() || next.lower().is_inclusive())
    {
        *prev = Interval::new(prev.lower().clone(), next.upper().clone()).ok()?;
        return Some(());
    }
    out.push(next);
    Some(())
}

fn interval_matches(exp: &Interval, got: &Interval) -> bool {
    bound_matches(exp.lower(), got.lower()) && bound_matches(exp.upper(), got.upper())
}

fn bound_matches(exp: &Bound, got: &Bound) -> bool {
    if exp.is_inclusive() != got.is_inclusive() {
        return false;
    }
    match (exp.endpoint(), got.endpoint()) {
        (Endpoint::NegInf, Endpoint::NegInf) | (Endpoint::PosInf, Endpoint::PosInf) => true,
        (Endpoint::Finite(a), Endpoint::Finite(b)) => trig_equiv::equivalent(a, b),
        _ => false,
    }
}
