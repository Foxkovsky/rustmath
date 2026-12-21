//! Extended first-order ODE solvers: linear/Bernoulli in `x(y)`,
//! reducible-to-homogeneous, radical homogeneous (`sqrt(x^2 +- y^2)`),
//! and regular-point implicit IVP specialization.
#![forbid(unsafe_code)]

use crate::ast::{Completeness, Expr, OdeForm, OdeSolution, RelOp, SymbolId, Unsupported};
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::super::deriv_rules;
use super::super::integrate;
use super::super::ode::{self, OdeProblem};
use super::super::ode_first_exact::bernoulli_form;
use super::super::ode_ivp;
use super::super::ode_ivp_solve;
use super::linear_parts;

/// Clears a denominator factor `den^(-1)` from `b` into `a`, turning `a*y' + num/den = 0`
/// into `(a*den)*y' + num = 0`.
fn clear_denom_pair(a: &Expr, b: &Expr) -> Result<(Expr, Expr), Unsupported> {
    let items: &[Expr] = match b {
        Expr::Mul(xs) => xs,
        other => core::slice::from_ref(other),
    };
    let mut dens = Vec::new();
    let mut nums = Vec::new();
    for item in items {
        if let Expr::Pow(base, exp) = item
            && ode::rat(exp) == Some(Rat::from_i64(-1))
        {
            dens.push(base.as_ref().clone());
        } else {
            nums.push(item.clone());
        }
    }
    if dens.is_empty() {
        return Ok((a.clone(), b.clone()));
    }
    let mut a_factors = vec![a.clone()];
    a_factors.extend(dens);
    let new_a = canon(&ode_ivp::normalize_product(&Expr::mul(a_factors)))?;
    let new_b = canon(&if nums.is_empty() {
        Expr::int(1)
    } else {
        Expr::mul(nums)
    })?;
    Ok((new_a, new_b))
}

/// Solves `a(x, y) y' + b(x, y) = 0` as a linear ODE in `x(y)`: `b dx/dy + a = 0`.
pub(super) fn linear_in_x(
    a: &Expr,
    b: &Expr,
    problem: &OdeProblem,
) -> Result<Option<OdeSolution>, Unsupported> {
    let (a, b) = clear_denom_pair(a, b)?;
    let (a, b) = (&a, &b);
    let x = &problem.independent;
    let y = &problem.dependent;
    if ode::contains_symbol(b, x) || ode::is_zero(b) {
        return Ok(None);
    }
    // Let `ode_reduction::affine` handle pure reciprocal-affine `y' = 1 / (a*x + b*y + c)` with full trace.
    if ode::rat(b).is_some()
        && let Some((ax, by, _)) = affine_xy(a, x, y)
        && !ax.is_zero()
        && !by.is_zero()
    {
        return Ok(None);
    }
    let x_sym = Expr::Symbol(x.clone());
    let Some((p, q)) = ode::split_linear(a, &x_sym) else {
        return Ok(None);
    };
    if ode::contains_symbol(&p, x)
        || ode::contains_symbol(&q, x)
        || ode::is_zero(&p)
        || ode::is_zero(&q)
    {
        return Ok(None);
    }
    let inv_b = Expr::pow(b.clone(), Expr::int(-1));
    let p_y = canon(&Expr::mul(vec![p, inv_b.clone()]))?;
    let q_y = canon(&Expr::mul(vec![Expr::int(-1), q, inv_b]))?;
    let Some((mu, _, integral)) = linear_parts(&p_y, &q_y, y)? else {
        return Ok(None);
    };
    let lhs = canon(&Expr::add(vec![
        ode_ivp::normalize_product(&Expr::mul(vec![mu, x_sym])),
        Expr::mul(vec![Expr::int(-1), integral]),
    ]))?;
    Ok(Some(implicit_c1(problem, lhs)?))
}

/// Solves `a(x, y) y' + b(x, y) = 0` as a Bernoulli ODE in `x(y)`: `dx/dy + P(y) x = Q(y) x^n`.
pub(super) fn bernoulli_in_x(
    a: &Expr,
    b: &Expr,
    problem: &OdeProblem,
) -> Result<Option<OdeSolution>, Unsupported> {
    let (a, b) = clear_denom_pair(a, b)?;
    let (a, b) = (&a, &b);
    let x = &problem.independent;
    let y = &problem.dependent;
    if ode::is_zero(b) || (ode::contains_symbol(b, x) && ode_ivp::split_power(b, x).is_none()) {
        return Ok(None);
    }
    let norm = ode_ivp::normalize_product(&Expr::mul(vec![
        a.clone(),
        Expr::pow(b.clone(), Expr::int(-1)),
    ]));
    let norm = canon(&norm)?;
    let Some((p, q, power)) = bernoulli_form(&norm, x)? else {
        return Ok(None);
    };
    let factor = Rat::one()
        .checked_sub(&power)
        .map_err(crate::canon::eval::to_unsupported)?;
    let p_lin = canon(&Expr::mul(vec![ode::number(&factor), p]))?;
    let q_lin = canon(&Expr::mul(vec![ode::number(&factor), Expr::int(-1), q]))?;
    if ode::contains_symbol(&q_lin, x) {
        return Ok(None);
    }
    let Some((mu, _, integral)) = linear_parts(&p_lin, &q_lin, y)? else {
        return Ok(None);
    };
    let lhs = canon(&Expr::add(vec![
        ode_ivp::normalize_product(&Expr::mul(vec![
            mu,
            Expr::pow(Expr::Symbol(x.clone()), ode::number(&factor)),
        ])),
        Expr::mul(vec![Expr::int(-1), integral]),
    ]))?;
    Ok(Some(implicit_c1(problem, lhs)?))
}

/// Solves `(a1*x + b1*y + c1) + (a2*x + b2*y + c2)*y' = 0` (parallel or intersecting)
/// and quadratic-ratio `(a1*x + b1*y + c1)^2 * y' = k * (a2*x + b2*y + c2)^2`.
pub(super) fn reducible_homogeneous(
    a: &Expr,
    b: &Expr,
    problem: &OdeProblem,
) -> Result<Option<OdeSolution>, Unsupported> {
    let x = &problem.independent;
    let y = &problem.dependent;
    if let (Some((a2, b2, c2)), Some((a1, b1, c1))) = (affine_xy(a, x, y), affine_xy(b, x, y)) {
        if c1.is_zero() && c2.is_zero() {
            return Ok(None);
        }
        let det = ode_ivp::sub(&ode_ivp::mul(&a1, &b2)?, &ode_ivp::mul(&a2, &b1)?)?;
        if det.is_zero() {
            return parallel_affine(a1, b1, c1, a2, b2, c2, problem);
        }
        let h = ode_ivp::div(
            &ode_ivp::sub(&ode_ivp::mul(&b1, &c2)?, &ode_ivp::mul(&b2, &c1)?)?,
            &det,
        )?;
        let k = ode_ivp::div(
            &ode_ivp::sub(&ode_ivp::mul(&c1, &a2)?, &ode_ivp::mul(&c2, &a1)?)?,
            &det,
        )?;
        return shifted_homogeneous(a, b, &h, &k, problem);
    }
    if let Some((h, k)) = squared_affine_shift(a, b, x, y)? {
        return shifted_homogeneous(a, b, &h, &k, problem);
    }
    Ok(None)
}

fn parallel_affine(
    a1: Rat,
    b1: Rat,
    c1: Rat,
    a2: Rat,
    b2: Rat,
    c2: Rat,
    problem: &OdeProblem,
) -> Result<Option<OdeSolution>, Unsupported> {
    let (a0, b0, k1, k2) = if !b2.is_zero() {
        let r = ode_ivp::div(&b1, &b2)?;
        (a2, b2, r, Rat::one())
    } else if !b1.is_zero() {
        let r = ode_ivp::div(&b2, &b1)?;
        (a1, b1, Rat::one(), r)
    } else {
        return Ok(None);
    };
    if a0.is_zero() || b0.is_zero() {
        return Ok(None);
    }
    // Let u = a0*x + b0*y => u' = a0 + b0*y' = a0 - b0 * (k1*u + c1)/(k2*u + c2).
    let u = SymbolId::new("u");
    let u_e = Expr::Symbol(u.clone());
    let num = canon(&Expr::add(vec![
        Expr::mul(vec![ode::number(&k2), u_e.clone()]),
        ode::number(&c2),
    ]))?;
    let den = canon(&Expr::add(vec![
        Expr::mul(vec![
            ode::number(&ode_ivp::sub(
                &ode_ivp::mul(&a0, &k2)?,
                &ode_ivp::mul(&b0, &k1)?,
            )?),
            u_e,
        ]),
        ode::number(&ode_ivp::sub(
            &ode_ivp::mul(&a0, &c2)?,
            &ode_ivp::mul(&b0, &c1)?,
        )?),
    ]))?;
    if ode::is_zero(&den) {
        return Ok(None);
    }
    let integrand = canon(&Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))]))?;
    let Some(left) = integrate::basic(&integrand, &u, 0)? else {
        return Ok(None);
    };
    let u_xy = Expr::add(vec![
        Expr::mul(vec![
            ode::number(&a0),
            Expr::Symbol(problem.independent.clone()),
        ]),
        Expr::mul(vec![
            ode::number(&b0),
            Expr::Symbol(problem.dependent.clone()),
        ]),
    ]);
    let lhs = canon(&Expr::add(vec![
        ode::substitute(&left, &u, &u_xy),
        Expr::mul(vec![
            Expr::int(-1),
            Expr::Symbol(problem.independent.clone()),
        ]),
    ]))?;
    Ok(Some(implicit_c1(problem, lhs)?))
}

fn shifted_homogeneous(
    a: &Expr,
    b: &Expr,
    h: &Rat,
    k: &Rat,
    problem: &OdeProblem,
) -> Result<Option<OdeSolution>, Unsupported> {
    let x = &problem.independent;
    let y = &problem.dependent;
    let x_shift = Expr::add(vec![Expr::Symbol(x.clone()), ode::number(h)]);
    let y_shift = Expr::add(vec![Expr::Symbol(y.clone()), ode::number(k)]);
    let a_s = canon_expand(&ode::substitute(
        &ode::substitute(a, x, &x_shift),
        y,
        &y_shift,
    ))?;
    let b_s = canon_expand(&ode::substitute(
        &ode::substitute(b, x, &x_shift),
        y,
        &y_shift,
    ))?;
    let slope_s = canon(&Expr::mul(vec![
        Expr::int(-1),
        b_s,
        Expr::pow(a_s, Expr::int(-1)),
    ]))?;
    let Some(sol_s) = super::homogeneous(&slope_s, problem)? else {
        return Ok(None);
    };
    let x_back = Expr::add(vec![Expr::Symbol(x.clone()), ode::number(&h.neg_val())]);
    let y_back = Expr::add(vec![Expr::Symbol(y.clone()), ode::number(&k.neg_val())]);
    let rel = ode::substitute(&ode::substitute(&sol_s.relation, x, &x_back), y, &y_back);
    Ok(Some(ode_ivp::make_solution(
        problem,
        OdeForm::Implicit,
        canon(&rel)?,
        vec![ode_ivp::constant()],
        Vec::new(),
        Vec::new(),
        Completeness::SoundOnly,
    )))
}

fn squared_affine_shift(
    a: &Expr,
    b: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let base_affine = |e: &Expr| -> Option<(Rat, Rat, Rat)> {
        match e {
            Expr::Pow(base, exp) if ode::rat(exp) == Some(Rat::from_i64(2)) => {
                affine_xy(base, x, y)
            }
            Expr::Mul(items) => {
                let mut found = None;
                for item in items {
                    if let Expr::Pow(base, exp) = item
                        && ode::rat(exp) == Some(Rat::from_i64(2))
                    {
                        found = affine_xy(base, x, y);
                    } else if ode::rat(item).is_none() {
                        return None;
                    }
                }
                found
            }
            _ => None,
        }
    };
    let (Some((a2, b2, c2)), Some((a1, b1, c1))) = (base_affine(a), base_affine(b)) else {
        return Ok(None);
    };
    if c1.is_zero() && c2.is_zero() {
        return Ok(None);
    }
    let det = ode_ivp::sub(&ode_ivp::mul(&a1, &b2)?, &ode_ivp::mul(&a2, &b1)?)?;
    if det.is_zero() {
        return Ok(None);
    }
    let h = ode_ivp::div(
        &ode_ivp::sub(&ode_ivp::mul(&b1, &c2)?, &ode_ivp::mul(&b2, &c1)?)?,
        &det,
    )?;
    let k = ode_ivp::div(
        &ode_ivp::sub(&ode_ivp::mul(&c1, &a2)?, &ode_ivp::mul(&c2, &a1)?)?,
        &det,
    )?;
    Ok(Some((h, k)))
}

fn affine_xy(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    let (ax, rest) = ode::split_linear(expr, &Expr::Symbol(x.clone()))?;
    let (by, c) = ode::split_linear(&rest, &Expr::Symbol(y.clone()))?;
    Some((ode::rat(&ax)?, ode::rat(&by)?, ode::rat(&c)?))
}

/// Cancels common `x^k` across `Pow(Add(...), -1)` and products during homogeneous `y = u*x` reduction.
pub(super) fn pull_x_out_of_sqrt(expr: &Expr, x: &SymbolId) -> Expr {
    ode_ivp::normalize_product(&factor_x_in_inv_sums(expr, x))
}

fn factor_x_in_inv_sums(expr: &Expr, x: &SymbolId) -> Expr {
    match expr {
        Expr::Pow(base, exp)
            if ode::rat(exp).is_some_and(|r| r.is_integer() && r.is_negative()) =>
        {
            let k = ode::rat(exp).and_then(|r| r.numer().to_i64()).unwrap_or(-1);
            if let Ok(exp_base) = canon_expand(base) {
                for deg in (1..=4i64).rev() {
                    let div_x = ode_ivp::normalize_product(&Expr::mul(vec![
                        exp_base.clone(),
                        Expr::pow(Expr::Symbol(x.clone()), Expr::int(-deg)),
                    ]));
                    if !ode::contains_symbol(&div_x, x) {
                        return Expr::mul(vec![
                            Expr::pow(Expr::Symbol(x.clone()), Expr::int(deg * k)),
                            Expr::pow(div_x, Expr::int(k)),
                        ]);
                    }
                }
            }
            expr.clone()
        }
        Expr::Add(items) => Expr::add(items.iter().map(|i| factor_x_in_inv_sums(i, x)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| factor_x_in_inv_sums(i, x)).collect()),
        other => other.clone(),
    }
}

pub(in crate::engine) fn implicit_ivp_outcome(
    solution: &OdeSolution,
    parsed: &OdeProblem,
    guards_fn: fn(
        &OdeProblem,
        &OdeSolution,
        &[super::super::kernels::KernelStep],
    ) -> Vec<crate::ast::Constraint>,
) -> Result<super::super::kernels::KernelOutcome, Unsupported> {
    let p = specialize_implicit_ivp(solution, parsed)
        .ok_or(Unsupported::OutOfScope("ode_implicit_ivp"))?;
    let mut r = super::super::kernels::outcome(
        p.relation.clone(),
        crate::ast::Obligation::OdeCheck {
            form: OdeForm::Implicit,
        },
        Some(crate::ast::Answer::Ode(p.clone())),
        Vec::new(),
    );
    r.guards = guards_fn(parsed, &p, &[]);
    r.step.rule = Some("ode_apply_ivp");
    if let Expr::Rel(RelOp::Eq, _, rhs) = &p.relation {
        r.step.detail = Some(super::super::m4_complex_steps::labelled_calculation(
            "C_1",
            rhs.as_ref().clone(),
        ));
    }
    Ok(r)
}

/// Specializes an implicit general solution `F(x, y) = C1` at a regular initial point `(x0, y0)`.
fn specialize_implicit_ivp(solution: &OdeSolution, problem: &OdeProblem) -> Option<OdeSolution> {
    if problem.order != 1 || solution.form != OdeForm::Implicit || solution.constants.len() != 1 {
        return None;
    }
    let c1 = &solution.constants[0];
    let Expr::Rel(RelOp::Eq, left, right) = &solution.relation else {
        return None;
    };
    let potential = if right.as_ref() == &Expr::Symbol(c1.clone()) {
        left.as_ref().clone()
    } else if left.as_ref() == &Expr::Symbol(c1.clone()) {
        right.as_ref().clone()
    } else {
        return None;
    };
    let (x0, y0) = ode_ivp_solve::condition(&problem.conditions, &problem.dependent, 0)?;
    let (a, _) = ode::derivative_form(
        &problem.equation,
        &problem.dependent,
        &problem.independent,
        1,
    )?;
    let (f_y, _) = deriv_rules::differentiate(&potential, &problem.dependent).ok()?;
    let eval_pt = |e: &Expr| {
        let s = ode::substitute(
            &ode::substitute(e, &problem.independent, &x0),
            &problem.dependent,
            &y0,
        );
        canon(&s).ok()
    };
    let a_pt = eval_pt(&a)?;
    let fy_pt = eval_pt(&f_y)?;
    if ode::is_zero(&a_pt) || ode::is_zero(&fy_pt) {
        return None;
    }
    let c_val = eval_pt(&potential)?;
    if ode::contains_symbol(&c_val, &problem.independent)
        || ode::contains_symbol(&c_val, &problem.dependent)
        || ode::contains_symbol(&c_val, c1)
    {
        return None;
    }
    let mut result = solution.clone();
    result.relation = Expr::rel(RelOp::Eq, potential, c_val);
    result.constants.clear();
    result.singular_solutions.clear();
    Some(result)
}

/// Merges same-base integer powers inside a product (`(1+x^2)^(-1) * (1+x^2)^2 -> 1+x^2`).
pub(in crate::engine) fn cancel_inverse_pairs(expr: Expr) -> Expr {
    let Expr::Mul(items) = expr else {
        return expr;
    };
    let mut bases: Vec<(Expr, i64)> = Vec::new();
    let mut other: Vec<Expr> = Vec::new();
    for item in items {
        let pair = match &item {
            Expr::Pow(b, e) => crate::canon::eval::as_rat(e)
                .filter(Rat::is_integer)
                .and_then(|r| r.numer().to_i64())
                .map(|k| (b.as_ref().clone(), k)),
            Expr::Int(_) | Expr::Rat(_) => None,
            _ => Some((item.clone(), 1)),
        };
        let Some((base, exp)) = pair else {
            other.push(item);
            continue;
        };
        if let Some(entry) = bases.iter_mut().find(|(b, _)| b == &base) {
            entry.1 = entry.1.saturating_add(exp);
        } else {
            bases.push((base, exp));
        }
    }
    for (base, exp) in bases {
        if exp == 1 {
            other.push(base);
        } else if exp != 0 {
            other.push(Expr::pow(base, Expr::int(exp)));
        }
    }
    match other.len() {
        0 => Expr::int(1),
        1 => other.remove(0),
        _ => Expr::mul(other),
    }
}

fn implicit_c1(problem: &OdeProblem, lhs: Expr) -> Result<OdeSolution, Unsupported> {
    let relation = Expr::rel(RelOp::Eq, lhs, Expr::Symbol(ode_ivp::constant()));
    Ok(ode_ivp::make_solution(
        problem,
        OdeForm::Implicit,
        canon(&relation)?,
        vec![ode_ivp::constant()],
        Vec::new(),
        Vec::new(),
        Completeness::SoundOnly,
    ))
}
