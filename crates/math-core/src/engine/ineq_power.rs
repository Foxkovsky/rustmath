//! Binomial (`a*x^n + c op 0`) and trinomial (`a*x^(2n) + b*x^n + c op 0`) power inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{
    Bound, CalcKind, CalcLine, Confidence, Expr, Interval, Obligation, RelOp, StepDetail, StepKind,
    SymbolId, Unsupported,
};
use crate::canon::eval::exact_nth_root_rat;
use crate::num::Rat;

use super::ineq_roots::finish;
use super::kernels::{KernelOutcome, KernelStep};
use super::poly_extract::{num_error, rat_expr};

const MAX_BINOMIAL_DEGREE: u32 = 16;
const MAX_TRINOMIAL_HALF_DEGREE: u32 = 12;

/// Parsed higher-degree binomial or trinomial power polynomial over `Q`.
pub(crate) enum PowerPoly {
    /// `a * x^n + c` with `3 <= n <= 16`, `a != 0`, `c != 0`.
    Binomial { n: u32, a: Rat, c: Rat },
    /// `a * x^(2n) + b * x^n + c` with `2 <= n <= 12`, `a != 0`, `b != 0`.
    Trinomial { n: u32, a: Rat, b: Rat, c: Rat },
}

fn add_term(out: &mut BTreeMap<u32, Rat>, deg: u32, val: &Rat) -> Option<()> {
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

fn collect_sparse_terms(
    expr: &Expr,
    var: &SymbolId,
    scale: &Rat,
    out: &mut BTreeMap<u32, Rat>,
) -> Option<()> {
    match expr {
        Expr::Int(v) => add_term(out, 0, &scale.checked_mul(&Rat::from_int(v.clone())).ok()?),
        Expr::Rat(r) => add_term(out, 0, &scale.checked_mul(r).ok()?),
        Expr::Symbol(s) if s == var => add_term(out, 1, scale),
        Expr::Add(items) => {
            for item in items {
                collect_sparse_terms(item, var, scale, out)?;
            }
            Some(())
        }
        Expr::Pow(base, exp) if **base == Expr::Symbol(var.clone()) => {
            let Expr::Int(k) = exp.as_ref() else {
                return None;
            };
            let deg = u32::try_from(k.to_i64()?).ok().filter(|&d| d <= 24)?;
            add_term(out, deg, scale)
        }
        Expr::Mul(items) => {
            let (mut coeff, mut deg) = (scale.clone(), 0u32);
            collect_mul_factors(items, var, &mut coeff, &mut deg)?;
            (deg <= 24).then(|| add_term(out, deg, &coeff)).flatten()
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

pub(crate) fn parse_problem_power_poly(
    problem: &Expr,
    var: &SymbolId,
) -> Option<(RelOp, PowerPoly)> {
    let Expr::Rel(op, left, right) = problem else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let mut terms = BTreeMap::new();
    collect_sparse_terms(left, var, &Rat::one(), &mut terms)?;
    collect_sparse_terms(right, var, &Rat::from_i64(-1), &mut terms)?;
    let nonzero: Vec<(u32, Rat)> = terms.into_iter().collect();
    let form = match nonzero.as_slice() {
        [(0, c), (n, a)] if (3..=MAX_BINOMIAL_DEGREE).contains(n) => PowerPoly::Binomial {
            n: *n,
            a: a.clone(),
            c: c.clone(),
        },
        [(0, c), (n, b), (m, a)] if *m == 2 * *n && (2..=MAX_TRINOMIAL_HALF_DEGREE).contains(n) => {
            PowerPoly::Trinomial {
                n: *n,
                a: a.clone(),
                b: b.clone(),
                c: c.clone(),
            }
        }
        [(n, b), (m, a)] if *m == 2 * *n && (2..=MAX_TRINOMIAL_HALF_DEGREE).contains(n) => {
            PowerPoly::Trinomial {
                n: *n,
                a: a.clone(),
                b: b.clone(),
                c: Rat::zero(),
            }
        }
        _ => return None,
    };
    Some((*op, form))
}

/// Returns true when `problem` is a univariate binomial/trinomial power inequality.
pub(crate) fn matches_poly_ineq(problem: &Expr, var: &SymbolId) -> bool {
    parse_problem_power_poly(problem, var).is_some()
}

#[derive(Clone)]
struct PowerRoot {
    sign: i8,
    abs_radicand: Rat,
    expr: Expr,
    even_mult: bool,
}

impl PowerRoot {
    fn cmp_exact(&self, other: &Self) -> Ordering {
        self.sign.cmp(&other.sign).then_with(|| match self.sign {
            -1 => other.abs_radicand.cmp(&self.abs_radicand),
            0 => Ordering::Equal,
            _ => self.abs_radicand.cmp(&other.abs_radicand),
        })
    }
}

fn root_expr(n: u32, r: &Rat) -> Result<Expr, Unsupported> {
    if r.is_zero() {
        return Ok(Expr::int(0));
    }
    if let Some(exact) = exact_nth_root_rat(r, n)? {
        return Ok(rat_expr(&exact));
    }
    if r.is_negative() {
        let pos = Expr::root(Expr::int(i64::from(n)), rat_expr(&r.neg_val()));
        return Ok(Expr::mul(vec![Expr::int(-1), pos]));
    }
    Ok(Expr::root(Expr::int(i64::from(n)), rat_expr(r)))
}

fn push_t_roots(
    n: u32,
    t: &Rat,
    double_t: bool,
    out: &mut Vec<PowerRoot>,
) -> Result<(), Unsupported> {
    if t.is_zero() {
        out.push(PowerRoot {
            sign: 0,
            abs_radicand: Rat::zero(),
            expr: Expr::int(0),
            even_mult: double_t || n.is_multiple_of(2),
        });
        return Ok(());
    }
    if n.is_multiple_of(2) {
        if t.is_negative() {
            return Ok(());
        }
        let pos = root_expr(n, t)?;
        let neg = Expr::mul(vec![Expr::int(-1), pos.clone()]);
        out.push(PowerRoot {
            sign: -1,
            abs_radicand: t.clone(),
            expr: neg,
            even_mult: double_t,
        });
        out.push(PowerRoot {
            sign: 1,
            abs_radicand: t.clone(),
            expr: pos,
            even_mult: double_t,
        });
    } else {
        let sign = if t.is_negative() { -1 } else { 1 };
        let abs_radicand = if t.is_negative() {
            t.neg_val()
        } else {
            t.clone()
        };
        out.push(PowerRoot {
            sign,
            abs_radicand,
            expr: root_expr(n, t)?,
            even_mult: double_t,
        });
    }
    Ok(())
}

type ExtractedRoots = (bool, Vec<PowerRoot>, Option<Vec<Rat>>);

fn extract_roots(form: &PowerPoly) -> Result<Option<ExtractedRoots>, Unsupported> {
    match form {
        PowerPoly::Binomial { n, a, c } => {
            let t = c.neg_val().checked_div(a).map_err(num_error)?;
            let mut roots = Vec::new();
            push_t_roots(*n, &t, false, &mut roots)?;
            roots.sort_by(PowerRoot::cmp_exact);
            Ok(Some((a.is_positive(), roots, None)))
        }
        PowerPoly::Trinomial { n, a, b, c } => {
            let b2 = b.checked_pow(2).map_err(num_error)?;
            let four_ac = Rat::from_i64(4)
                .checked_mul(a)
                .map_err(num_error)?
                .checked_mul(c)
                .map_err(num_error)?;
            let disc = b2.checked_sub(&four_ac).map_err(num_error)?;
            if disc.is_negative() {
                return Ok(Some((a.is_positive(), Vec::new(), Some(Vec::new()))));
            }
            let Some(sqrt_d) = exact_nth_root_rat(&disc, 2)? else {
                return Ok(None);
            };
            let two_a = Rat::from_i64(2).checked_mul(a).map_err(num_error)?;
            let mut t1 = b
                .neg_val()
                .checked_sub(&sqrt_d)
                .map_err(num_error)?
                .checked_div(&two_a)
                .map_err(num_error)?;
            let mut t2 = b
                .neg_val()
                .checked_add(&sqrt_d)
                .map_err(num_error)?
                .checked_div(&two_a)
                .map_err(num_error)?;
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
            roots.sort_by(PowerRoot::cmp_exact);
            Ok(Some((a.is_positive(), roots, Some(vec![t1, t2]))))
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

fn build_intervals(
    op: RelOp,
    lead_pos: bool,
    roots: &[PowerRoot],
) -> Result<Vec<Interval>, Unsupported> {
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
            push_coalesced(&mut raw, Interval::new(lower, upper)?)?;
        }
        if cell < k && include_zero {
            let e = roots[cell].expr.clone();
            push_coalesced(
                &mut raw,
                Interval::new(Bound::closed(e.clone()), Bound::closed(e))?,
            )?;
        }
    }
    Ok(raw)
}

fn push_coalesced(out: &mut Vec<Interval>, next: Interval) -> Result<(), Unsupported> {
    if let Some(prev) = out.last_mut()
        && prev.upper().endpoint() == next.lower().endpoint()
        && (prev.upper().is_inclusive() || next.lower().is_inclusive())
    {
        *prev = Interval::new(prev.lower().clone(), next.upper().clone())?;
        return Ok(());
    }
    out.push(next);
    Ok(())
}

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

fn prefix_step(
    current: &Expr,
    var: &SymbolId,
    op: RelOp,
    form: &PowerPoly,
    t_roots: Option<&[Rat]>,
) -> Option<(Option<&'static str>, KernelStep)> {
    match form {
        PowerPoly::Binomial { n, a, c } => binomial_prefix(current, var, op, *n, a, c),
        PowerPoly::Trinomial { n, a, .. } => trinomial_prefix(current, var, op, *n, a, t_roots?),
    }
}

fn binomial_prefix(
    current: &Expr,
    var: &SymbolId,
    op: RelOp,
    n: u32,
    a: &Rat,
    c: &Rat,
) -> Option<(Option<&'static str>, KernelStep)> {
    let rhs = c.neg_val().checked_div(a).ok()?;
    let flipped = a.is_negative();
    let after_op = if flipped { flip_op(op) } else { op };
    let after = Expr::rel(
        after_op,
        Expr::pow(Expr::Symbol(var.clone()), Expr::int(i64::from(n))),
        rat_expr(&rhs),
    );
    if after == *current || crate::verify::is_no_op(current, &after) {
        return None;
    }
    let rule = if flipped {
        "ineq_linear_flip_negative"
    } else {
        "ineq_linear_isolate"
    };
    Some((
        Some(rule),
        KernelStep {
            after,
            obligation: Obligation::InequalityPreserved {
                scale: Some(rat_expr(a)),
                flipped,
            },
            args: vec![rat_expr(a)],
            kind: StepKind::Transform,
            rule: Some(rule),
            detail: None,
            substeps: Vec::new(),
        },
    ))
}

fn trinomial_prefix(
    current: &Expr,
    var: &SymbolId,
    op: RelOp,
    n: u32,
    a: &Rat,
    t_roots: &[Rat],
) -> Option<(Option<&'static str>, KernelStep)> {
    let [t1, t2] = t_roots else {
        return None;
    };
    let xn = Expr::pow(Expr::Symbol(var.clone()), Expr::int(i64::from(n)));
    let f1 = Expr::add(vec![xn.clone(), rat_expr(&t1.neg_val())]);
    let f2 = Expr::add(vec![xn, rat_expr(&t2.neg_val())]);
    let factored = if a.is_one() {
        Expr::mul(vec![f1, f2])
    } else {
        Expr::mul(vec![rat_expr(a), f1, f2])
    };
    let after = Expr::rel(op, factored, Expr::int(0));
    if after == *current || crate::verify::is_no_op(current, &after) {
        return None;
    }
    Some((
        Some("ineq_factor_poly"),
        KernelStep {
            after,
            obligation: Obligation::InequalityPreserved {
                scale: None,
                flipped: false,
            },
            args: Vec::new(),
            kind: StepKind::Transform,
            rule: Some("ineq_factor_poly"),
            detail: None,
            substeps: Vec::new(),
        },
    ))
}

fn roots_detail(var: &SymbolId, roots: &[PowerRoot]) -> Option<StepDetail> {
    if roots.is_empty() {
        return None;
    }
    let lines: Vec<CalcLine> = roots
        .iter()
        .enumerate()
        .map(|(i, r)| CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(Expr::Symbol(SymbolId::new(format!(
                "{}_{}",
                var.as_str(),
                i + 1
            )))),
            var: Some(var.clone()),
            formula: None,
            chain: vec![r.expr.clone()],
            confidence: Confidence::Proved,
        })
        .collect();
    Some(StepDetail::Calculations(lines))
}

/// Solves a higher-degree binomial or trinomial power polynomial inequality.
pub(crate) fn solve(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, form)) = parse_problem_power_poly(problem, var) else {
        return Ok(None);
    };
    let Some((lead_pos, roots, t_roots)) = extract_roots(&form)? else {
        return Ok(None);
    };
    let intervals = build_intervals(op, lead_pos, &roots)?;
    let prefix = prefix_step(current, var, op, &form, t_roots.as_deref());
    let final_base = prefix
        .as_ref()
        .map_or_else(|| current.clone(), |(_, s)| s.after.clone());
    let mut result = match finish(&final_base, var, intervals, Vec::new())? {
        Some(mut out) => {
            if out.step.detail.is_none() {
                out.step.detail = roots_detail(var, &roots);
            }
            out
        }
        None => return Ok(None),
    };
    if let Some((_, first)) = prefix {
        result = super::ineq_steps::prepend(result, vec![(first.rule, first)]);
    }
    Ok(Some(result))
}
