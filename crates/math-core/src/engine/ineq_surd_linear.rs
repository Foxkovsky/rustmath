//! Constant-surd-coefficient linear (`A*x + B op 0`) and scaled rational
//! (`C * P(x)/Q(x) op 0`) inequality solver.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Bound, Expr, FuncKind, Interval, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;
use crate::poly::rational::extract_rational;

use super::exp_common_base::push_denom_guards;
use super::ineq_extra::{
    finish, flip_op, holds, intervals_from_checks, relation, roots_of, sorted_roots,
};
use super::kernels::KernelOutcome;
use super::poly_extract::{num_error, rat_expr};

/// Solves constant-surd linear (`A*x + B op 0`) or constant-surd-scaled rational
/// (`C * P(x)/Q(x) op 0`) inequalities.
pub(super) fn solve_surd_ineq(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(out) = solve_surd_linear(current, problem, var)? {
        return Ok(Some(out));
    }
    solve_surd_scaled_rational(current, problem, var)
}

fn solve_surd_linear(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let (Some((la, lb)), Some((ra, rb))) =
        (extract_affine(left, var)?, extract_affine(right, var)?)
    else {
        return Ok(None);
    };
    let a = canon_expand(&Expr::add(vec![la, Expr::mul(vec![Expr::int(-1), ra])]))?;
    let b = canon_expand(&Expr::add(vec![lb, Expr::mul(vec![Expr::int(-1), rb])]))?;
    if !a.free_symbols().is_empty() || !b.free_symbols().is_empty() {
        return Ok(None);
    }
    let Some(sign_a) = surd_const_sign(&a)? else {
        return Ok(None);
    };
    if sign_a == Ordering::Equal {
        let Some(sign_b) = surd_const_sign(&b)? else {
            return Ok(None);
        };
        let intervals = if holds(op, sign_b) {
            vec![Interval::all_reals()]
        } else {
            Vec::new()
        };
        return finish(current, var, intervals, Vec::new());
    }
    let neg_b = canon_expand(&Expr::mul(vec![Expr::int(-1), b]))?;
    let x0 = simplify_surd_quotient(&neg_b, &a)?;
    let eff_op = if sign_a == Ordering::Greater {
        op
    } else {
        flip_op(op)
    };
    let intervals = half_line_intervals(eff_op, x0.clone())?;
    let mut result = finish(current, var, intervals, Vec::new())?;
    if let Some(s0) = QuadSurd::try_from_expr(&x0)? {
        let sign_fn = |pt: &QuadSurd| -> Option<Option<Ordering>> {
            let cmp = pt.checked_sub(&s0).ok()?.sign_real().ok()?;
            Some(Some(if sign_a == Ordering::Greater {
                cmp
            } else {
                cmp.reverse()
            }))
        };
        if let Some(out) = &mut result {
            out.step.detail =
                super::ineq_chart::display(core::slice::from_ref(&s0), sign_fn, var, op);
        }
    }
    Ok(result)
}

fn solve_surd_scaled_rational(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    let (eff0, expr) = if matches!(right, Expr::Int(v) if v.is_zero()) {
        (op, left)
    } else if matches!(left, Expr::Int(v) if v.is_zero()) {
        (flip_op(op), right)
    } else {
        return Ok(None);
    };
    let Some((const_part, var_part)) = split_const_factor(expr, var) else {
        return Ok(None);
    };
    let Some(sign_c) = surd_const_sign(&const_part)? else {
        return Ok(None);
    };
    if sign_c == Ordering::Equal {
        return Ok(None);
    }
    let Some(form) = extract_rational(&var_part, var)? else {
        return Ok(None);
    };
    let eff_op = if sign_c == Ordering::Greater {
        eff0
    } else {
        flip_op(eff0)
    };
    let mut crit = roots_of(&form.numer)?;
    crit.extend(roots_of(&form.denom)?);
    let critical = sorted_roots(crit)?;
    let check = |pt: &QuadSurd| -> Result<bool, Unsupported> {
        let d = form.denom.eval_surd(pt)?;
        if d.is_zero() {
            return Ok(false);
        }
        let n = form.numer.eval_surd(pt)?;
        Ok(holds(eff_op, n.checked_div(&d)?.sign_real()?))
    };
    let intervals = intervals_from_checks(&critical, check, check)?;
    let mut guards = Vec::new();
    push_denom_guards(&form, var, &mut guards);
    let mut result = finish(current, var, intervals, guards)?;
    let sign_fn = |pt: &QuadSurd| -> Option<Option<Ordering>> {
        let d = form.denom.eval_surd(pt).ok()?;
        if d.is_zero() {
            return Some(None);
        }
        let n = form.numer.eval_surd(pt).ok()?;
        let s = n.checked_div(&d).ok()?.sign_real().ok()?;
        Some(Some(if sign_c == Ordering::Greater {
            s
        } else {
            s.reverse()
        }))
    };
    if let Some(out) = &mut result {
        out.step.detail = super::ineq_chart::display(&critical, sign_fn, var, op);
    }
    Ok(result)
}

/// Extracts `(A, B)` such that `expr = A*var + B` with `A, B` free of `var`.
fn extract_affine(expr: &Expr, var: &SymbolId) -> Result<Option<(Expr, Expr)>, Unsupported> {
    if !expr.free_symbols().contains(var) {
        return Ok(Some((Expr::int(0), expr.clone())));
    }
    match expr {
        Expr::Symbol(s) if s == var => Ok(Some((Expr::int(1), Expr::int(0)))),
        Expr::Add(items) => {
            let (mut a_terms, mut b_terms) = (Vec::new(), Vec::new());
            for item in items {
                let Some((a, b)) = extract_affine(item, var)? else {
                    return Ok(None);
                };
                if !matches!(a, Expr::Int(ref v) if v.is_zero()) {
                    a_terms.push(a);
                }
                if !matches!(b, Expr::Int(ref v) if v.is_zero()) {
                    b_terms.push(b);
                }
            }
            let a = match a_terms.len() {
                0 => Expr::int(0),
                1 => a_terms.remove(0),
                _ => Expr::add(a_terms),
            };
            let b = match b_terms.len() {
                0 => Expr::int(0),
                1 => b_terms.remove(0),
                _ => Expr::add(b_terms),
            };
            Ok(Some((a, b)))
        }
        Expr::Mul(items) => {
            let mut consts = Vec::new();
            let mut lin: Option<(Expr, Expr)> = None;
            for item in items {
                if !item.free_symbols().contains(var) {
                    consts.push(item.clone());
                } else if lin.is_none() {
                    let Some(pair) = extract_affine(item, var)? else {
                        return Ok(None);
                    };
                    lin = Some(pair);
                } else {
                    return Ok(None);
                }
            }
            let Some((a, b)) = lin else {
                return Ok(None);
            };
            let scale = match consts.len() {
                0 => Expr::int(1),
                1 => consts.remove(0),
                _ => Expr::mul(consts),
            };
            Ok(Some((
                Expr::mul(vec![scale.clone(), a]),
                Expr::mul(vec![scale, b]),
            )))
        }
        _ => Ok(None),
    }
}

fn split_const_factor(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut consts, mut vars) = (Vec::new(), Vec::new());
    for item in items {
        if item.free_symbols().contains(var) {
            vars.push(item.clone());
        } else {
            consts.push(item.clone());
        }
    }
    if consts.is_empty() || vars.is_empty() {
        return None;
    }
    let c = match consts.len() {
        1 => consts.remove(0),
        _ => Expr::mul(consts),
    };
    let v = match vars.len() {
        1 => vars.remove(0),
        _ => Expr::mul(vars),
    };
    Some((c, v))
}

fn simplify_surd_quotient(num: &Expr, den: &Expr) -> Result<Expr, Unsupported> {
    if let (Some(sn), Some(sd)) = (
        QuadSurd::try_from_expr(&canon(num)?)?,
        QuadSurd::try_from_expr(&canon(den)?)?,
    ) && !sd.is_zero()
        && let Ok(q) = sn.checked_div(&sd)
    {
        return canon(&q.to_expr());
    }
    if let Some(sd) = QuadSurd::try_from_expr(&canon(den)?)?
        && !sd.b().is_zero()
    {
        let conj = QuadSurd::new(sd.a().clone(), sd.b().neg_val(), sd.d().clone())?;
        let norm = sd.checked_mul(&conj)?;
        if norm.b().is_zero() && !norm.a().is_zero() {
            let inv = Rat::one().checked_div(norm.a()).map_err(num_error)?;
            let rationalized = canon_expand(&Expr::mul(vec![
                rat_expr(&inv),
                num.clone(),
                conj.to_expr(),
            ]))?;
            if let Some(clean) = simplify_rad_sum(&rationalized)? {
                return canon(&clean);
            }
            return canon(&rationalized);
        }
    }
    if let Some(r) = proportional_surd_ratio(num, den)? {
        return Ok(rat_expr(&r));
    }
    canon(&Expr::mul(vec![
        num.clone(),
        Expr::pow(den.clone(), Expr::int(-1)),
    ]))
}

/// Checks if `num == r * den` for an exact rational `r` when both are sums of square-root terms.
fn proportional_surd_ratio(num: &Expr, den: &Expr) -> Result<Option<Rat>, Unsupported> {
    let (Some(n_terms), Some(d_terms)) = (rad_terms(num)?, rad_terms(den)?) else {
        return Ok(None);
    };
    let Some((d0, c_den)) = d_terms.iter().find(|(_, c)| !c.is_zero()) else {
        return Ok(None);
    };
    let Some((_, c_num)) = n_terms.iter().find(|(d, _)| d == d0) else {
        return Ok(None);
    };
    let r = c_num.checked_div(c_den).map_err(num_error)?;
    let diff = canon_expand(&Expr::add(vec![
        num.clone(),
        Expr::mul(vec![rat_expr(&r.neg_val()), den.clone()]),
    ]))?;
    Ok(matches!(diff, Expr::Int(v) if v.is_zero()).then_some(r))
}

/// Proves the exact sign of a constant `QuadSurd` or 2-term square-root sum `c1*sqrt(d1) + c2*sqrt(d2)`.
fn surd_const_sign(expr: &Expr) -> Result<Option<Ordering>, Unsupported> {
    let c = canon_expand(expr)?;
    if let Some(s) = QuadSurd::try_from_expr(&c)? {
        return Ok(Some(s.sign_real()?));
    }
    let Some(terms) = rad_terms(&c)? else {
        return Ok(None);
    };
    let nonzero: Vec<_> = terms.into_iter().filter(|(_, k)| !k.is_zero()).collect();
    match nonzero.as_slice() {
        [] => Ok(Some(Ordering::Equal)),
        [(_, k)] => Ok(Some(k.cmp(&Rat::zero()))),
        [(d1, c1), (d2, c2)] => {
            let s1 = c1.cmp(&Rat::zero());
            let s2 = c2.cmp(&Rat::zero());
            if s1 == s2 {
                return Ok(Some(s1));
            }
            let lhs = c1
                .checked_mul(c1)
                .map_err(num_error)?
                .checked_mul(d1)
                .map_err(num_error)?;
            let rhs = c2
                .checked_mul(c2)
                .map_err(num_error)?
                .checked_mul(d2)
                .map_err(num_error)?;
            let cmp = lhs.cmp(&rhs);
            Ok(Some(if s1 == Ordering::Greater {
                cmp
            } else {
                cmp.reverse()
            }))
        }
        _ => Ok(None),
    }
}

/// Decomposes a constant expression into `sum c_i * sqrt(d_i)` with `d_i > 0` rational.
fn rad_terms(expr: &Expr) -> Result<Option<Vec<(Rat, Rat)>>, Unsupported> {
    let expanded = canon_expand(expr)?;
    let items = match &expanded {
        Expr::Add(v) => v.as_slice(),
        o => core::slice::from_ref(o),
    };
    let mut out: Vec<(Rat, Rat)> = Vec::new();
    for item in items {
        let Some((rad, coeff)) = single_rad_term(item)? else {
            return Ok(None);
        };
        if let Some(entry) = out.iter_mut().find(|(d, _)| *d == rad) {
            entry.1 = entry.1.checked_add(&coeff).map_err(num_error)?;
        } else {
            out.push((rad, coeff));
        }
    }
    Ok(Some(out))
}

fn simplify_rad_sum(expr: &Expr) -> Result<Option<Expr>, Unsupported> {
    let Some(terms) = rad_terms(expr)? else {
        return Ok(None);
    };
    let mut parts = Vec::new();
    for (rad, coeff) in terms {
        if coeff.is_zero() {
            continue;
        }
        if rad.is_one() {
            parts.push(rat_expr(&coeff));
        } else if coeff.is_one() {
            parts.push(Expr::func(FuncKind::Sqrt, vec![rat_expr(&rad)]));
        } else {
            parts.push(Expr::mul(vec![
                rat_expr(&coeff),
                Expr::func(FuncKind::Sqrt, vec![rat_expr(&rad)]),
            ]));
        }
    }
    Ok(Some(match parts.len() {
        0 => Expr::int(0),
        1 => parts.remove(0),
        _ => Expr::add(parts),
    }))
}

fn single_rad_term(expr: &Expr) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let factors = match expr {
        Expr::Mul(v) => v.as_slice(),
        o => core::slice::from_ref(o),
    };
    let (mut coeff, mut rad) = (Rat::one(), Rat::one());
    for f in factors {
        if let Some(r) = crate::canon::eval::as_rat(f) {
            coeff = coeff.checked_mul(&r).map_err(num_error)?;
        } else if let Expr::Func(FuncKind::Sqrt, args) = f
            && let [inner] = args.as_slice()
            && let Some(d) = crate::canon::eval::as_rat(&canon(inner)?)
            && d.is_positive()
        {
            rad = rad.checked_mul(&d).map_err(num_error)?;
        } else {
            return Ok(None);
        }
    }
    let surd = QuadSurd::from_sqrt_rat(&rad)?;
    let total_coeff = coeff
        .checked_mul(if surd.b().is_zero() {
            surd.a()
        } else {
            surd.b()
        })
        .map_err(num_error)?;
    let eff_rad = if surd.b().is_zero() {
        Rat::one()
    } else {
        Rat::from_int(surd.d().clone())
    };
    Ok(Some((eff_rad, total_coeff)))
}

fn half_line_intervals(op: RelOp, x0: Expr) -> Result<Vec<Interval>, Unsupported> {
    Ok(match op {
        RelOp::Lt => vec![Interval::new(Bound::neg_inf(), Bound::open(x0))?],
        RelOp::Le => vec![Interval::new(Bound::neg_inf(), Bound::closed(x0))?],
        RelOp::Gt => vec![Interval::new(Bound::open(x0), Bound::pos_inf())?],
        RelOp::Ge => vec![Interval::new(Bound::closed(x0), Bound::pos_inf())?],
        RelOp::Neq => vec![
            Interval::new(Bound::neg_inf(), Bound::open(x0.clone()))?,
            Interval::new(Bound::open(x0), Bound::pos_inf())?,
        ],
        RelOp::Eq => Vec::new(),
    })
}
