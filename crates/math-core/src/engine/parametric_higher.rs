//! Parametric higher-degree factored equations (degree `3..=6`):
//! factorable cubics/quartics, parametric biquadratics, shifted biquadratics,
//! and parametric bicubics.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Completeness, Condition, Expr, Obligation, RelOp, Root, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::parametric_guards::perfect_square_poly;
use super::parametric_helpers::{Branch, finish};
use super::parametric_higher_cond::{
    extend_cond, linear_root_val, param_interval, point_in_bounds, single_param,
};
use super::parametric_higher_merge::{FactorSpec, solve_factors};

/// True when `parametric_higher` can factor and solve `problem` for `var`.
pub(crate) fn supported(problem: &Expr, var: &SymbolId) -> Result<bool, Unsupported> {
    let Some(poly) = residual_poly(problem, var)? else {
        return Ok(false);
    };
    let deg = poly.degree_in(var);
    if !(3..=6).contains(&deg) {
        return Ok(false);
    }
    Ok(decompose(&poly, var)?.is_some())
}

/// Solves a factorable parametric higher-degree polynomial equation for `var`.
pub(super) fn solve(problem: &Expr, var: &SymbolId) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(poly) = residual_poly(problem, var)? else {
        return Ok(None);
    };
    let deg = poly.degree_in(var);
    if !(3..=6).contains(&deg) {
        return Ok(None);
    }
    let Some(decomp) = decompose(&poly, var)? else {
        return Ok(None);
    };
    let Some(branches) = build_branches(decomp, deg)? else {
        return Ok(None);
    };
    let finished = finish(var, branches, problem, &[])?;
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after: finished.after,
            obligation: finished.obligation,
            args: Vec::new(),
            kind: finished.kind,
            rule: None,
            detail: finished.detail,
            substeps: Vec::new(),
        },
        answer: Some(finished.answer),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

enum Decomp {
    Factors(Vec<FactorSpec>),
    Bicubic(MultiPoly, MultiPoly),
}

fn build_branches(decomp: Decomp, deg: u32) -> Result<Option<Vec<Branch>>, Unsupported> {
    match decomp {
        Decomp::Factors(factors) => solve_factors(&factors, deg),
        Decomp::Bicubic(r1, r2) => bicubic_branches(&r1, &r2),
    }
}

fn residual_poly(problem: &Expr, var: &SymbolId) -> Result<Option<MultiPoly>, Unsupported> {
    if !matches!(problem, Expr::Rel(RelOp::Eq, _, _)) {
        return Ok(None);
    }
    let Some(residual) = super::poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    let Some(poly) = MultiPoly::from_expr(&residual)? else {
        return Ok(None);
    };
    if poly.degree_in(var) < 3 {
        return Ok(None);
    }
    Ok(Some(poly))
}

fn decompose(poly: &MultiPoly, var: &SymbolId) -> Result<Option<Decomp>, Unsupported> {
    let deg = poly.degree_in(var);
    if deg == 6 {
        return try_bicubic(poly, var);
    }
    if deg == 4 {
        if let Some(d) = try_biquadratic(poly, var)? {
            return Ok(Some(d));
        }
        if let Some(d) = try_shifted_biquadratic(poly, var)? {
            return Ok(Some(d));
        }
    }
    try_linear_factors(poly, var)
}

fn try_biquadratic(poly: &MultiPoly, var: &SymbolId) -> Result<Option<Decomp>, Unsupported> {
    let coeffs = poly.coeffs_in(var);
    if coeffs.contains_key(&3) || coeffs.contains_key(&1) {
        return Ok(None);
    }
    let a = coeffs.get(&4).cloned().unwrap_or_else(MultiPoly::zero);
    let Some(a_const) = a.as_constant().cloned().filter(|v| !v.is_zero()) else {
        return Ok(None);
    };
    let b = coeffs.get(&2).cloned().unwrap_or_else(MultiPoly::zero);
    let c = coeffs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let disc = super::parametric::discriminant(&a, &b, &c)?;
    let Some((q, scale)) = perfect_square_poly(&disc) else {
        return Ok(None);
    };
    let Some(scale_sqrt) = super::parametric_higher_cond::exact_rat_sqrt(&scale) else {
        return Ok(None);
    };
    let q = q.checked_scale(&scale_sqrt)?;
    let two_a = a_const
        .checked_mul(&Rat::from_i64(2))
        .map_err(super::poly_extract::num_error)?;
    let inv = Rat::one()
        .checked_div(&two_a)
        .map_err(super::poly_extract::num_error)?;
    let u1 = b.checked_neg()?.checked_add(&q)?.checked_scale(&inv)?;
    let u2 = b.checked_neg()?.checked_sub(&q)?.checked_scale(&inv)?;
    let one = MultiPoly::one();
    let zero = MultiPoly::zero();
    Ok(Some(Decomp::Factors(vec![
        FactorSpec::Quad(one.clone(), zero.clone(), u1.checked_neg()?),
        FactorSpec::Quad(one, zero, u2.checked_neg()?),
    ])))
}

fn try_shifted_biquadratic(
    poly: &MultiPoly,
    var: &SymbolId,
) -> Result<Option<Decomp>, Unsupported> {
    let coeffs = poly.coeffs_in(var);
    let a = coeffs.get(&4).cloned().unwrap_or_else(MultiPoly::zero);
    let b = coeffs.get(&3).cloned().unwrap_or_else(MultiPoly::zero);
    let (Some(a_c), Some(b_c)) = (a.as_constant().cloned(), b.as_constant().cloned()) else {
        return Ok(None);
    };
    if a_c.is_zero() || b_c.is_zero() {
        return Ok(None);
    }
    let s = b_c
        .checked_div(
            &a_c.checked_mul(&Rat::from_i64(4))
                .map_err(super::poly_extract::num_error)?,
        )
        .map_err(super::poly_extract::num_error)?;
    let shifted_var = MultiPoly::var(var.clone()).checked_sub(&MultiPoly::constant(s.clone()))?;
    let shifted = poly.substitute_var(var, &shifted_var)?;
    let sc = shifted.coeffs_in(var);
    if sc.contains_key(&3) || sc.contains_key(&1) {
        return Ok(None);
    }
    let Some(Decomp::Factors(u_factors)) = try_biquadratic(&shifted, var)? else {
        return Ok(None);
    };
    let two_s = s
        .checked_mul(&Rat::from_i64(2))
        .map_err(super::poly_extract::num_error)?;
    let s2 = s.checked_mul(&s).map_err(super::poly_extract::num_error)?;
    let mut out = Vec::with_capacity(u_factors.len());
    for f in u_factors {
        let FactorSpec::Quad(_, _, c_u) = f else {
            return Ok(None);
        };
        let c_x = c_u.checked_add(&MultiPoly::constant(s2.clone()))?;
        out.push(FactorSpec::Quad(
            MultiPoly::one(),
            MultiPoly::constant(two_s.clone()),
            c_x,
        ));
    }
    Ok(Some(Decomp::Factors(out)))
}

fn try_bicubic(poly: &MultiPoly, var: &SymbolId) -> Result<Option<Decomp>, Unsupported> {
    let coeffs = poly.coeffs_in(var);
    if [5, 4, 2, 1].iter().any(|k| coeffs.contains_key(k)) {
        return Ok(None);
    }
    let a = coeffs.get(&6).cloned().unwrap_or_else(MultiPoly::zero);
    let Some(a_c) = a.as_constant().cloned().filter(|v| !v.is_zero()) else {
        return Ok(None);
    };
    let b = coeffs.get(&3).cloned().unwrap_or_else(MultiPoly::zero);
    let c = coeffs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let disc = super::parametric::discriminant(&a, &b, &c)?;
    let Some((q, scale)) = perfect_square_poly(&disc) else {
        return Ok(None);
    };
    let Some(scale_sqrt) = super::parametric_higher_cond::exact_rat_sqrt(&scale) else {
        return Ok(None);
    };
    let q = q.checked_scale(&scale_sqrt)?;
    let inv = Rat::one()
        .checked_div(
            &a_c.checked_mul(&Rat::from_i64(2))
                .map_err(super::poly_extract::num_error)?,
        )
        .map_err(super::poly_extract::num_error)?;
    let u1 = b.checked_neg()?.checked_add(&q)?.checked_scale(&inv)?;
    let u2 = b.checked_neg()?.checked_sub(&q)?.checked_scale(&inv)?;
    let (Some(r1), Some(r2)) = (exact_monomial_cbrt(&u1), exact_monomial_cbrt(&u2)) else {
        return Ok(None);
    };
    Ok(Some(Decomp::Bicubic(r1, r2)))
}

fn exact_monomial_cbrt(poly: &MultiPoly) -> Option<MultiPoly> {
    if poly.is_zero() {
        return Some(MultiPoly::zero());
    }
    if poly.terms().len() != 1 {
        return None;
    }
    let (mono, coeff) = poly.terms().iter().next()?;
    if mono.values().any(|e| *e % 3 != 0) {
        return None;
    }
    let cr = exact_rat_cbrt(coeff)?;
    let mut out = MultiPoly::constant(cr);
    for (sym, exp) in mono {
        out = out
            .checked_mul(&MultiPoly::var(sym.clone()).checked_pow(exp / 3).ok()?)
            .ok()?;
    }
    Some(out)
}

fn exact_rat_cbrt(r: &Rat) -> Option<Rat> {
    let neg = r.is_negative();
    let abs = r.abs();
    let n = abs.numer().to_i64()?;
    let d = abs.denom().to_i64()?;
    let cn = exact_i64_cbrt(n)?;
    let cd = exact_i64_cbrt(d)?;
    let val = Rat::from_i64(cn).checked_div(&Rat::from_i64(cd)).ok()?;
    Some(if neg { val.neg_val() } else { val })
}

fn exact_i64_cbrt(v: i64) -> Option<i64> {
    if v < 0 {
        return None;
    }
    if v <= 1 {
        return Some(v);
    }
    let est = (v as f64).cbrt().round() as i64;
    ((est.saturating_sub(2).max(1))..=(est.saturating_add(2)))
        .find(|&c| c.checked_mul(c).and_then(|s| s.checked_mul(c)) == Some(v))
}

fn try_linear_factors(poly: &MultiPoly, var: &SymbolId) -> Result<Option<Decomp>, Unsupported> {
    let mut rem = poly.clone();
    let mut factors = Vec::new();
    let candidates = linear_candidates(poly, var)?;
    for _ in 0..5 {
        let deg = rem.degree_in(var);
        if deg <= 1 {
            break;
        }
        let mut found = None;
        for (a_f, b_f, fac_poly) in &candidates {
            if let Some(q) = rem.exact_div_by(fac_poly)? {
                found = Some((a_f.clone(), b_f.clone(), q));
                break;
            }
        }
        let Some((a_f, b_f, next_rem)) = found else {
            if deg <= 2 && !factors.is_empty() {
                break;
            }
            return Ok(None);
        };
        factors.push(FactorSpec::Linear(a_f, b_f));
        rem = next_rem;
    }
    let deg = rem.degree_in(var);
    if deg == 0 {
        if rem.as_constant().is_none() {
            return Ok(None);
        }
    } else if deg == 1 {
        let c = rem.coeffs_in(var);
        factors.push(FactorSpec::Linear(
            c.get(&1).cloned().unwrap_or_else(MultiPoly::zero),
            c.get(&0).cloned().unwrap_or_else(MultiPoly::zero),
        ));
    } else if deg == 2 {
        let c = rem.coeffs_in(var);
        factors.push(FactorSpec::Quad(
            c.get(&2).cloned().unwrap_or_else(MultiPoly::zero),
            c.get(&1).cloned().unwrap_or_else(MultiPoly::zero),
            c.get(&0).cloned().unwrap_or_else(MultiPoly::zero),
        ));
    } else {
        return Ok(None);
    }
    Ok((!factors.is_empty()).then_some(Decomp::Factors(factors)))
}

fn linear_candidates(
    poly: &MultiPoly,
    var: &SymbolId,
) -> Result<Vec<(MultiPoly, MultiPoly, MultiPoly)>, Unsupported> {
    let x = MultiPoly::var(var.clone());
    let mut out = Vec::new();
    let mut push_lin = |a: MultiPoly, b: MultiPoly| -> Result<(), Unsupported> {
        let fac = a.checked_mul(&x)?.checked_add(&b)?;
        out.push((a, b, fac));
        Ok(())
    };
    for c in [0, 1, -1, 2, -2, 3, -3, 4, -4] {
        push_lin(MultiPoly::one(), MultiPoly::constant(Rat::from_i64(c)))?;
    }
    for (a, b) in [(2, 1), (2, -1), (2, 3), (2, -3), (3, 1), (3, -1)] {
        push_lin(
            MultiPoly::constant(Rat::from_i64(a)),
            MultiPoly::constant(Rat::from_i64(b)),
        )?;
    }
    let params: Vec<SymbolId> = poly
        .to_expr()
        .free_symbols()
        .into_iter()
        .filter(|s| s != var)
        .collect();
    for p in &params {
        let pv = MultiPoly::var(p.clone());
        for k in [1, -1, 2, -2] {
            let scaled = pv.checked_scale(&Rat::from_i64(k))?;
            push_lin(MultiPoly::one(), scaled)?;
        }
        push_lin(pv.clone(), MultiPoly::constant(Rat::from_i64(-1)))?;
        push_lin(pv, MultiPoly::one())?;
    }
    Ok(out)
}

/// Builds exact branches for `(x^3 - r1^3)(x^3 - r2^3) = 0`.
fn bicubic_branches(r1: &MultiPoly, r2: &MultiPoly) -> Result<Option<Vec<Branch>>, Unsupported> {
    let e1 = canon(&r1.to_expr())?;
    let e2 = canon(&r2.to_expr())?;
    let obl = Obligation::RootIsolation { degree: 6 };
    let diff = r1.checked_sub(r2)?;
    let mut branches = Vec::new();
    if diff.is_zero() {
        branches.push(Branch {
            condition: Condition::empty(),
            answer: make_bicubic_roots(vec![(e1, 2)]),
            obligation: obl,
        });
        return Ok(Some(branches));
    }
    if diff.as_constant().is_some() {
        branches.push(Branch {
            condition: Condition::empty(),
            answer: make_bicubic_roots(vec![(e1, 1), (e2, 1)]),
            obligation: obl,
        });
    } else {
        let eq = crate::canon::interval::canonical_guard(RelOp::Eq, diff.to_expr(), Expr::int(0))?;
        let neq =
            crate::canon::interval::canonical_guard(RelOp::Neq, diff.to_expr(), Expr::int(0))?;
        let rep = if e1.free_symbols().len() <= e2.free_symbols().len() {
            e1.clone()
        } else {
            e2.clone()
        };
        branches.push(Branch {
            condition: Condition::from_guards([eq]),
            answer: make_bicubic_roots(vec![(rep, 2)]),
            obligation: obl.clone(),
        });
        branches.push(Branch {
            condition: Condition::from_guards([neq]),
            answer: make_bicubic_roots(vec![(e1, 1), (e2, 1)]),
            obligation: obl,
        });
    }
    let mut out = Vec::new();
    for b in branches {
        let Some(split) = split_bicubic_zeros(b, r1, r2)? else {
            return Ok(None);
        };
        out.extend(split);
    }
    Ok(Some(out))
}

fn split_bicubic_zeros(
    branch: Branch,
    r1: &MultiPoly,
    r2: &MultiPoly,
) -> Result<Option<Vec<Branch>>, Unsupported> {
    for r in [r1, r2] {
        if r.is_zero() || r.as_constant().is_some() {
            continue;
        }
        let Some(sym) = single_param(r) else {
            continue;
        };
        let eq = crate::canon::interval::canonical_guard(RelOp::Eq, r.to_expr(), Expr::int(0))?;
        let neq = crate::canon::interval::canonical_guard(RelOp::Neq, r.to_expr(), Expr::int(0))?;
        if branch
            .condition
            .guards()
            .iter()
            .any(|g| g == &eq || g == &neq)
        {
            continue;
        }
        if let Some((lo, hi)) = param_interval(&branch.condition, &sym) {
            let Some(root_val) = linear_root_val(r, &sym) else {
                continue;
            };
            if !point_in_bounds(&root_val, &lo, &hi) {
                continue;
            }
        }
        let mut eq_b = branch.clone();
        eq_b.condition = extend_cond(&branch.condition, eq);
        bump_zero_root_mult(&mut eq_b, r)?;
        let mut neq_b = branch.clone();
        neq_b.condition = extend_cond(&branch.condition, neq);
        return Ok(Some(vec![eq_b, neq_b]));
    }
    Ok(Some(vec![branch]))
}

fn bump_zero_root_mult(branch: &mut Branch, zero_r: &MultiPoly) -> Result<(), Unsupported> {
    let Answer::RootSet { ref mut roots, .. } = branch.answer else {
        return Ok(());
    };
    let z_expr = canon(&zero_r.to_expr())?;
    for root in roots.iter_mut() {
        if canon(&root.expr)? == z_expr {
            root.expr = Expr::int(0);
            root.multiplicity = root.multiplicity.saturating_mul(3);
        }
    }
    Ok(())
}

fn make_bicubic_roots(mut items: Vec<(Expr, u8)>) -> Answer {
    items.sort_by(|l, r| l.0.cmp(&r.0));
    Answer::RootSet {
        roots: items
            .into_iter()
            .map(|(expr, multiplicity)| Root { expr, multiplicity })
            .collect(),
        completeness: Completeness::Complete,
    }
}
