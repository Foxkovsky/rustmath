//! Branch-condition simplification and domain-guard specialization.

use std::collections::BTreeMap;

use crate::ast::{Condition, Constraint, Expr, Guard, MathConst, RelOp, SymbolId, Unsupported};
use crate::poly::multivar::MultiPoly;

use super::parametric_helpers::substitute_into;

/// Specializes global domain guards under one branch's constant bindings.
pub(super) fn specialize_guards(
    guards: &[Constraint],
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Result<Option<Vec<Constraint>>, Unsupported> {
    let mut specialized = Vec::new();
    for guard in guards {
        let simplified = match simplify_constraint(guard, bindings) {
            Ok(value) => value,
            Err(Unsupported::OutOfScope(reason))
                if !reason.contains("budget") && !reason.contains("exceeded") =>
            {
                // An undefined guard makes this branch infeasible, not the whole solve.
                return Ok(None);
            }
            Err(error) => return Err(error),
        };
        match constraint_truth(&simplified) {
            Some(false) => return Ok(None),
            Some(true) => continue,
            None => specialized.push(simplified),
        }
    }
    Ok(Some(specialized))
}

/// Drops guards implied by the specialized domain; `None` means infeasible.
pub(super) fn prune_condition(
    condition: &Condition,
    specialized: &[Constraint],
) -> Option<Condition> {
    let mut kept = Vec::new();
    for guard in condition.guards() {
        if guard_contradicts(guard, specialized) {
            return None;
        }
        if !guard_implied(guard, specialized) {
            kept.push(guard.clone());
        }
    }
    Some(Condition::from_guards(kept))
}

fn simplify_constraint(
    constraint: &Constraint,
    bindings: &BTreeMap<SymbolId, Expr>,
) -> Result<Constraint, Unsupported> {
    let simplified = |expr: &Expr| -> Result<Expr, Unsupported> {
        let substituted = substitute_into(expr, bindings);
        crate::canon::canon(&substituted)
    };
    Ok(match constraint {
        Constraint::NonZero(expr) => Constraint::NonZero(simplified(expr)?),
        Constraint::NonNegative(expr) => Constraint::NonNegative(simplified(expr)?),
        Constraint::Positive(expr) => Constraint::Positive(simplified(expr)?),
        Constraint::Negative(expr) => Constraint::Negative(simplified(expr)?),
        Constraint::Zero(expr) => Constraint::Zero(simplified(expr)?),
    })
}

fn guard_implied(guard: &Guard, constraints: &[Constraint]) -> bool {
    if guard.op() == RelOp::Neq && expr_provably_nonzero(guard.lhs(), constraints) {
        return true;
    }
    constraints
        .iter()
        .any(|constraint| match (guard.op(), constraint) {
            (RelOp::Eq, Constraint::Zero(expr)) | (RelOp::Neq, Constraint::NonZero(expr)) => {
                same_up_to_sign(guard.lhs(), expr)
            }
            (RelOp::Gt, Constraint::Positive(expr)) | (RelOp::Lt, Constraint::Negative(expr)) => {
                same_expr(guard.lhs(), expr)
            }
            (RelOp::Ge, Constraint::Positive(expr) | Constraint::NonNegative(expr)) => {
                same_expr(guard.lhs(), expr)
            }
            _ => false,
        })
}

fn guard_contradicts(guard: &Guard, constraints: &[Constraint]) -> bool {
    if guard.op() == RelOp::Eq && expr_provably_nonzero(guard.lhs(), constraints) {
        return true;
    }
    constraints
        .iter()
        .any(|constraint| match (guard.op(), constraint) {
            (RelOp::Eq, Constraint::NonZero(expr)) | (RelOp::Neq, Constraint::Zero(expr)) => {
                same_up_to_sign(guard.lhs(), expr)
            }
            (RelOp::Eq, Constraint::Positive(expr) | Constraint::Negative(expr)) => {
                same_up_to_sign(guard.lhs(), expr)
            }
            (RelOp::Gt, Constraint::Negative(expr) | Constraint::Zero(expr))
            | (RelOp::Ge, Constraint::Negative(expr))
            | (RelOp::Lt, Constraint::NonNegative(expr) | Constraint::Zero(expr))
            | (RelOp::Le, Constraint::Positive(expr)) => same_expr(guard.lhs(), expr),
            _ => false,
        })
}

pub(super) fn expr_provably_nonzero(expr: &Expr, constraints: &[Constraint]) -> bool {
    let listed = constraints.iter().any(|constraint| {
        matches!(
            constraint,
            Constraint::NonZero(known) | Constraint::Positive(known) | Constraint::Negative(known)
                if same_up_to_sign(expr, known)
        )
    });
    if listed {
        return true;
    }
    match expr {
        Expr::Int(value) => !value.is_zero(),
        Expr::Rat(value) => !value.is_zero(),
        Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Mul(items) => {
            !items.is_empty()
                && items
                    .iter()
                    .all(|item| expr_provably_nonzero(item, constraints))
        }
        Expr::Pow(base, exponent) => {
            matches!(exponent.as_ref(), Expr::Int(value) if !value.is_zero())
                && expr_provably_nonzero(base, constraints)
        }
        _ => false,
    }
}

fn same_expr(left: &Expr, right: &Expr) -> bool {
    match (MultiPoly::from_expr(left), MultiPoly::from_expr(right)) {
        (Ok(Some(left)), Ok(Some(right))) => left == right,
        _ => left == right,
    }
}

fn same_up_to_sign(left: &Expr, right: &Expr) -> bool {
    match (MultiPoly::from_expr(left), MultiPoly::from_expr(right)) {
        (Ok(Some(l)), Ok(Some(r))) => l == r || l.checked_neg().ok() == Some(r),
        _ => left == right,
    }
}

fn constraint_truth(constraint: &Constraint) -> Option<bool> {
    let expr = match constraint {
        Constraint::NonZero(expr)
        | Constraint::NonNegative(expr)
        | Constraint::Positive(expr)
        | Constraint::Negative(expr)
        | Constraint::Zero(expr) => expr,
    };
    let value = super::steps_m1_arith::numeric(expr)?;
    Some(match constraint {
        Constraint::NonZero(_) => !value.is_zero(),
        Constraint::NonNegative(_) => !value.is_negative(),
        Constraint::Positive(_) => value.is_positive(),
        Constraint::Negative(_) => value.is_negative(),
        Constraint::Zero(_) => value.is_zero(),
    })
}

/// Decomposes a non-constant univariate polynomial `p = scale * q^2` when exact,
/// folding any exact rational square factor of `|scale|` into `q` so `|scale| = 1`
/// whenever `p` is a rational square (or its negative).
pub(super) fn perfect_square_poly(poly: &MultiPoly) -> Option<(MultiPoly, crate::num::Rat)> {
    use crate::num::Rat;
    let expr = poly.to_expr();
    let vars = expr.free_symbols();
    if vars.len() != 1 {
        return perfect_square_multivar(poly);
    }
    let var = vars.iter().next()?;
    let uni = crate::poly::unipoly::UniPoly::from_expr(&expr, var)
        .ok()
        .flatten()?;
    let deg = uni.degree()?;
    if deg < 2 || !deg.is_multiple_of(2) {
        return None;
    }
    let lead = uni.coeff(deg);
    let monic = uni.monic().ok()?;
    let half = deg / 2;
    let mut root = vec![Rat::zero(); half + 1];
    root[half] = Rat::one();
    let two = Rat::from_i64(2);
    for k in (0..half).rev() {
        let mut sum = Rat::zero();
        for i in (k + 1)..half {
            sum = sum
                .checked_add(&root[i].checked_mul(&root[half + k - i]).ok()?)
                .ok()?;
        }
        root[k] = monic
            .coeff(half + k)
            .checked_sub(&sum)
            .ok()?
            .checked_div(&two)
            .ok()?;
    }
    let q = crate::poly::unipoly::UniPoly::from_coeffs(root).ok()?;
    if q.checked_mul(&q).ok()? != monic {
        return None;
    }
    let abs_lead = lead.abs();
    let (q_scaled, scale) = if let Ok(Some(r)) = abs_lead.checked_exact_sqrt() {
        let sign = if lead.is_negative() {
            Rat::from_i64(-1)
        } else {
            Rat::one()
        };
        (q.checked_scale(&r).ok()?, sign)
    } else {
        (q, lead)
    };
    let q_multi = MultiPoly::from_expr(&q_scaled.to_expr(var)).ok()??;
    Some((q_multi, scale))
}

fn perfect_square_multivar(poly: &MultiPoly) -> Option<(MultiPoly, crate::num::Rat)> {
    if poly.terms().len() == 1 {
        let (mono, coeff) = poly.terms().iter().next()?;
        if mono.is_empty() || coeff.is_zero() || mono.values().any(|e| *e % 2 != 0) {
            return None;
        }
        let mut q = MultiPoly::one();
        for (sym, exp) in mono {
            q = q
                .checked_mul(&MultiPoly::var(sym.clone()).checked_pow(exp / 2).ok()?)
                .ok()?;
        }
        return fold_square_scale(q, coeff);
    }
    for pivot in poly.to_expr().free_symbols() {
        if let Some(found) = perfect_square_along_pivot(poly, &pivot) {
            return Some(found);
        }
    }
    None
}

fn perfect_square_along_pivot(
    poly: &MultiPoly,
    pivot: &SymbolId,
) -> Option<(MultiPoly, crate::num::Rat)> {
    use crate::num::Rat;
    let coeffs = poly.coeffs_in(pivot);
    let deg = *coeffs.keys().next_back()?;
    if deg < 2 || deg % 2 != 0 || deg > 8 {
        return None;
    }
    let lead = coeffs.get(&deg)?.as_constant().cloned()?;
    if lead.is_zero() {
        return None;
    }
    let inv_lead = Rat::one().checked_div(&lead).ok()?;
    let half = usize::try_from(deg / 2).ok()?;
    let mut root = vec![MultiPoly::zero(); half + 1];
    root[half] = MultiPoly::one();
    let half_rat = Rat::one().checked_div(&Rat::from_i64(2)).ok()?;
    for k in (0..half).rev() {
        let mut sum = MultiPoly::zero();
        for i in (k + 1)..half {
            sum = sum
                .checked_add(&root[i].checked_mul(&root[half + k - i]).ok()?)
                .ok()?;
        }
        let target_idx = u32::try_from(half + k).ok()?;
        let monic_c = coeffs
            .get(&target_idx)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .checked_scale(&inv_lead)
            .ok()?;
        root[k] = monic_c
            .checked_sub(&sum)
            .ok()?
            .checked_scale(&half_rat)
            .ok()?;
    }
    let mut q = MultiPoly::zero();
    let pvar = MultiPoly::var(pivot.clone());
    for (k, c) in root.into_iter().enumerate() {
        let kp = u32::try_from(k).ok()?;
        q = q
            .checked_add(&c.checked_mul(&pvar.checked_pow(kp).ok()?).ok()?)
            .ok()?;
    }
    (q.checked_mul(&q).ok()?.checked_scale(&lead).ok()? == *poly)
        .then(|| fold_square_scale(q, &lead))
        .flatten()
}

fn fold_square_scale(q: MultiPoly, lead: &crate::num::Rat) -> Option<(MultiPoly, crate::num::Rat)> {
    use crate::num::Rat;
    let abs_lead = lead.abs();
    if let Ok(Some(r)) = abs_lead.checked_exact_sqrt() {
        let sign = if lead.is_negative() {
            Rat::from_i64(-1)
        } else {
            Rat::one()
        };
        Some((q.checked_scale(&r).ok()?, sign))
    } else {
        Some((q, lead.clone()))
    }
}

pub(super) fn square_discriminant_branches(
    a: &MultiPoly,
    b: &MultiPoly,
    root_poly: &MultiPoly,
    scale: &crate::num::Rat,
    base: &[crate::ast::Guard],
) -> Result<Vec<super::parametric_helpers::Branch>, Unsupported> {
    use crate::ast::{Answer, BaseSet, Condition, Obligation, RelOp};
    use crate::canon::interval::canonical_guard;
    let guard_poly = perfect_square_poly(root_poly)
        .map(|(inner, _)| inner)
        .unwrap_or_else(|| root_poly.clone());
    let nz_guard = canonical_guard(RelOp::Neq, guard_poly.to_expr(), Expr::int(0))?;
    let already_nonzero = base.iter().any(|g| g == &nz_guard);
    let (nz_answer, nz_obl) = if scale.is_negative() {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        (
            two_roots_from_square(a, b, root_poly, scale)?,
            Obligation::RootIsolation { degree: 2 },
        )
    };
    if already_nonzero {
        return Ok(vec![super::parametric_helpers::Branch {
            condition: Condition::from_guards(base.iter().cloned()),
            answer: nz_answer,
            obligation: nz_obl,
        }]);
    }
    let zero_guard = canonical_guard(RelOp::Eq, guard_poly.to_expr(), Expr::int(0))?;
    Ok(vec![
        super::parametric_helpers::Branch {
            condition: Condition::from_guards(base.iter().cloned().chain(Some(zero_guard))),
            answer: super::parametric::double_root(a, b)?,
            obligation: Obligation::RootIsolation { degree: 2 },
        },
        super::parametric_helpers::Branch {
            condition: Condition::from_guards(base.iter().cloned().chain(Some(nz_guard))),
            answer: nz_answer,
            obligation: nz_obl,
        },
    ])
}

fn two_roots_from_square(
    a: &MultiPoly,
    b: &MultiPoly,
    root_poly: &MultiPoly,
    scale: &crate::num::Rat,
) -> Result<crate::ast::Answer, Unsupported> {
    let denominator = a.checked_scale(&crate::num::Rat::from_i64(2))?;
    if scale.is_one() {
        let neg_b = b.checked_neg()?;
        let plus = super::parametric::poly_ratio(&neg_b.checked_add(root_poly)?, &denominator)?;
        let minus = super::parametric::poly_ratio(&neg_b.checked_sub(root_poly)?, &denominator)?;
        let mut roots = vec![(plus, 1), (minus, 1)];
        roots.sort_by(|left, right| left.0.cmp(&right.0));
        return Ok(super::parametric::root_set(roots));
    }
    let minus_b = b.checked_neg()?.to_expr();
    let sqrt_scale = Expr::func(
        crate::ast::FuncKind::Sqrt,
        vec![super::poly_extract::rat_expr(scale)],
    );
    let root = Expr::mul(vec![root_poly.to_expr(), sqrt_scale]);
    let plus = super::parametric::ratio_expr(
        &Expr::add(vec![minus_b.clone(), root.clone()]),
        &denominator,
    )?;
    let minus = super::parametric::ratio_expr(
        &Expr::add(vec![minus_b, Expr::mul(vec![Expr::int(-1), root])]),
        &denominator,
    )?;
    let mut roots = vec![(plus, 1), (minus, 1)];
    roots.sort_by(|left, right| left.0.cmp(&right.0));
    Ok(super::parametric::root_set(roots))
}
