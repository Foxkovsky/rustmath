//! Affine-radical (`a*sqrt(u) + b OP c`) and rational-times-sqrt
//! (`P(x)/sqrt(Q(x)) OP 0`, `sqrt(Q(x))/P(x) OP 0`, `P(x)*sqrt(Q(x)) OP 0`) inequalities.

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, Interval, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::ineq_extra::{finish, flip_op, relation, roots_of, sorted_roots};
use super::kernels::KernelOutcome;

/// Isolates `c * root_n(u) + rest OP 0` into `root_n(u) OP' rhs` for nonzero rational `c`.
pub(super) fn affine_single_radical(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(RelOp, u32, Expr, Expr)> {
    let mut terms = Vec::new();
    flatten_signed(left, 1, &mut terms);
    flatten_signed(right, -1, &mut terms);
    let mut found: Option<(Rat, u32, Expr)> = None;
    let mut rest = Vec::new();
    for (sign, term) in terms {
        if let Some((coeff, deg, rad)) = scaled_nth_radical(&term) {
            if found.is_some() {
                return None;
            }
            let signed = if sign < 0 { coeff.neg_val() } else { coeff };
            found = Some((signed, deg, rad));
        } else {
            rest.push(if sign < 0 {
                Expr::mul(vec![Expr::int(-1), term])
            } else {
                term
            });
        }
    }
    let (coeff, deg, radicand) = found?;
    if coeff.is_zero() || rest.iter().any(contains_radical_node) {
        return None;
    }
    let neg_rest = if rest.is_empty() {
        Expr::int(0)
    } else {
        Expr::mul(vec![Expr::int(-1), Expr::add(rest)])
    };
    let inv = Rat::one().checked_div(&coeff).ok()?;
    let rhs = canon(&Expr::mul(vec![Expr::Rat(inv), neg_rest])).ok()?;
    let eff_op = if coeff.is_negative() { flip_op(op) } else { op };
    Some((eff_op, deg, radicand, rhs))
}

/// Solves `factor * sqrt(rad) OP 0`, `factor / sqrt(rad) OP 0`, or `sqrt(rad) / factor OP 0`.
pub(super) fn solve_rational_sqrt(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let (eff_op, expr) = if is_zero_expr(right) {
        (op, left)
    } else if is_zero_expr(left) {
        (flip_op(op), right)
    } else {
        return Ok(None);
    };
    let Some((factor, radicand, sqrt_in_denom)) = parse_rational_sqrt(expr, var) else {
        return Ok(None);
    };
    let Some(rad_poly) = UniPoly::from_expr(&radicand, var)? else {
        return Ok(None);
    };
    let Some(fac_form) = extract_rational(&factor, var)? else {
        return Ok(None);
    };
    if rad_poly.is_zero() || fac_form.denom.is_zero() {
        return Ok(None);
    }
    let mut crit = roots_of(&rad_poly)?;
    crit.extend(roots_of(&fac_form.numer)?);
    crit.extend(roots_of(&fac_form.denom)?);
    let critical = sorted_roots(crit)?;
    let intervals = build_intervals(
        eff_op,
        &fac_form.numer,
        &fac_form.denom,
        &rad_poly,
        sqrt_in_denom,
        &critical,
    )?;
    let mut guards = vec![if sqrt_in_denom {
        Constraint::positive(radicand)
    } else {
        Constraint::non_negative(radicand)
    }];
    for g in fac_form.guards {
        let c = Constraint::non_zero(g);
        if !guards.contains(&c) {
            guards.push(c);
        }
    }
    if fac_form.denom.degree().is_some_and(|d| d >= 1) {
        let c = Constraint::non_zero(fac_form.denom.to_expr(var));
        if !guards.contains(&c) {
            guards.push(c);
        }
    }
    let chart_points = super::m2_sign_chart::points_of(critical);
    let result = finish(current, var, intervals, guards.clone())?;
    super::m2_sign_chart::attach(result, problem, var, op, chart_points, &guards)
}

fn build_intervals(
    op: RelOp,
    f_num: &UniPoly,
    f_den: &UniPoly,
    rad: &UniPoly,
    sqrt_in_denom: bool,
    critical: &[QuadSurd],
) -> Result<Vec<Interval>, Unsupported> {
    let eval_holds = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let r_sign = rad.eval_surd(pt)?.sign_real()?;
        if r_sign == Ordering::Less || (sqrt_in_denom && r_sign == Ordering::Equal) {
            return Ok(false);
        }
        let d_sign = f_den.eval_surd(pt)?.sign_real()?;
        if d_sign == Ordering::Equal {
            return Ok(false);
        }
        let n_sign = f_num.eval_surd(pt)?.sign_real()?;
        let val_sign = if r_sign == Ordering::Equal || n_sign == Ordering::Equal {
            Ordering::Equal
        } else if n_sign == d_sign {
            Ordering::Greater
        } else {
            Ordering::Less
        };
        Ok(super::ineq_extra::holds(op, val_sign))
    };
    super::ineq_extra::intervals_from_checks(critical, &eval_holds, &eval_holds)
}

fn parse_rational_sqrt(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr, bool)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut sqrt_term: Option<(Expr, bool)> = None;
    let mut rest = Vec::new();
    for f in factors {
        if let Some((rad, in_den)) = sqrt_factor(f, var) {
            if sqrt_term.is_some() {
                return None;
            }
            sqrt_term = Some((rad, in_den));
        } else {
            if contains_radical_node(f) {
                return None;
            }
            rest.push(f.clone());
        }
    }
    let (radicand, in_denom) = sqrt_term?;
    let factor = match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    };
    Some((factor, radicand, in_denom))
}

fn sqrt_factor(expr: &Expr, var: &SymbolId) -> Option<(Expr, bool)> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && let [rad] = args.as_slice()
        && rad.free_symbols().contains(var)
    {
        return Some((rad.clone(), false));
    }
    if let Expr::Pow(base, exp) = expr
        && matches!(exp.as_ref(), Expr::Int(v) if *v == crate::num::Int::from_i64(-1))
        && let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
        && let [rad] = args.as_slice()
        && rad.free_symbols().contains(var)
    {
        return Some((rad.clone(), true));
    }
    None
}

fn scaled_nth_radical(expr: &Expr) -> Option<(Rat, u32, Expr)> {
    if let Some((deg, rad)) = super::ineq_steps::parse_radical_term(expr) {
        return Some((Rat::one(), deg, rad));
    }
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut coeff = Rat::one();
    let mut found: Option<(u32, Expr)> = None;
    for f in factors {
        if let Some(r) = const_rat(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if found.is_none()
            && let Some(pair) = super::ineq_steps::parse_radical_term(f)
        {
            found = Some(pair);
        } else {
            return None;
        }
    }
    let (deg, rad) = found?;
    (!coeff.is_zero()).then_some((coeff, deg, rad))
}

fn const_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(r) => Some(r.clone()),
        _ if expr.free_symbols().is_empty() => crate::canon::eval::as_rat(&canon(expr).ok()?),
        _ => None,
    }
}

fn flatten_signed(expr: &Expr, sign: i8, out: &mut Vec<(i8, Expr)>) {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_signed(item, sign, out);
            }
        }
        other => out.push((sign, other.clone())),
    }
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| flatten_mul(i, out)),
        other => out.push(other),
    }
}

fn contains_radical_node(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _))
        || expr.any_child(contains_radical_node)
}

fn is_zero_expr(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(v) if v.is_zero())
}
