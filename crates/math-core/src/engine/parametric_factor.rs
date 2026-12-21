//! Factored leading-coefficient and factored-discriminant splits for parametric quadratics.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Condition, Expr, Guard, Obligation, RelOp, SymbolId, Unsupported,
};
use crate::canon::interval::canonical_guard;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::parametric::{double_root, linear_branches, nonzero_quadratic, two_roots};
use super::parametric_helpers::Branch;
use super::poly_extract::num_error;

fn guard(op: RelOp, poly: &MultiPoly) -> Result<Guard, Unsupported> {
    canonical_guard(op, poly.to_expr(), Expr::int(0))
}

fn cond(base: &[Guard], extra: impl IntoIterator<Item = Guard>) -> Condition {
    Condition::from_guards(base.iter().cloned().chain(extra))
}

/// Factors a composite leading coefficient (`a*b` or univariate `a^2 - 6a + 8`) into distinct factors.
pub(super) fn split_leading_factors(poly: &MultiPoly) -> Vec<MultiPoly> {
    if poly.terms().len() == 1
        && let Some((mono, _)) = poly.terms().iter().next()
        && mono.len() >= 2
    {
        return mono.keys().cloned().map(MultiPoly::var).collect();
    }
    let expr = poly.to_expr();
    let syms = expr.free_symbols();
    if syms.len() != 1 {
        return Vec::new();
    }
    let Some(sym) = syms.into_iter().next() else {
        return Vec::new();
    };
    let Ok(Some(uni)) = UniPoly::from_expr(&expr, &sym) else {
        return Vec::new();
    };
    if uni.degree().is_none_or(|d| d < 2) {
        return Vec::new();
    }
    let Ok(factored) = crate::poly::factor::factor_unipoly(&uni) else {
        return Vec::new();
    };
    if factored.factors.len() < 2 {
        return Vec::new();
    }
    factored
        .factors
        .into_iter()
        .filter_map(|f| MultiPoly::from_expr(&f.poly.to_expr(&sym)).ok().flatten())
        .filter(|p| !p.is_zero() && p.as_constant().is_none())
        .collect()
}

/// Splits `a*x^2 + b*x + c = 0` when `a` factors into `>= 2` distinct non-constant factors.
pub(super) fn composite_leading_branches(
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    factors: &[MultiPoly],
    base: &[Guard],
) -> Result<Vec<Branch>, Unsupported> {
    let mut branches = Vec::new();
    let mut nz_prefix = base.to_vec();
    for factor in factors {
        let mut eq_base = nz_prefix.clone();
        eq_base.push(guard(RelOp::Eq, factor)?);
        let rb = reduce_under_zero(b, factor)?;
        let rc = reduce_under_zero(c, factor)?;
        branches.extend(linear_branches(&rb, &rc, &eq_base)?);
        nz_prefix.push(guard(RelOp::Neq, factor)?);
    }
    let (mut da, mut db, mut dc) = (a.clone(), b.clone(), c.clone());
    for factor in factors {
        if let (Some(qa), Some(qb), Some(qc)) = (
            da.exact_div_by(factor)?,
            db.exact_div_by(factor)?,
            dc.exact_div_by(factor)?,
        ) {
            (da, db, dc) = (qa, qb, qc);
        }
    }
    branches.extend(nonzero_quadratic(&da, &db, &dc, &nz_prefix)?);
    Ok(branches)
}

/// Splits `a*x^2 + b*x + c = 0` when `disc = a * q` with linear non-constant `q`
/// (e.g. `(a+2)x^2 + 2(a+2)x + 2 = 0` where `disc = 4a(a+2)`).
pub(super) fn linear_quotient_disc_branches(
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
    disc: &MultiPoly,
    q: &MultiPoly,
    base: &[Guard],
) -> Result<Option<Vec<Branch>>, Unsupported> {
    if !same_linear_univariate(a, q) {
        return Ok(None);
    }
    let mut branches = Vec::new();
    let mut zero_base = base.to_vec();
    zero_base.push(guard(RelOp::Eq, a)?);
    let rb = reduce_under_zero(b, a)?;
    let rc = reduce_under_zero(c, a)?;
    branches.extend(linear_branches(&rb, &rc, &zero_base)?);
    let combos = [
        (RelOp::Gt, RelOp::Gt, 1i8),
        (RelOp::Gt, RelOp::Eq, 0),
        (RelOp::Gt, RelOp::Lt, -1),
        (RelOp::Lt, RelOp::Lt, 1),
        (RelOp::Lt, RelOp::Eq, 0),
        (RelOp::Lt, RelOp::Gt, -1),
    ];
    for (op_a, op_q, sign) in combos {
        let mut gs = base.to_vec();
        gs.push(guard(op_a, a)?);
        gs.push(guard(op_q, q)?);
        if !linear_guards_feasible(&gs) {
            continue;
        }
        let (answer, obligation) = match sign {
            1 => (
                two_roots(a, b, c, disc)?,
                Obligation::RootIsolation { degree: 2 },
            ),
            0 => (double_root(a, b)?, Obligation::RootIsolation { degree: 2 }),
            _ => (
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                },
                Obligation::NoSolutionProof,
            ),
        };
        branches.push(Branch {
            condition: cond(&gs, []),
            answer,
            obligation,
        });
    }
    Ok(Some(branches))
}

fn same_linear_univariate(a: &MultiPoly, q: &MultiPoly) -> bool {
    let (ea, eq) = (a.to_expr(), q.to_expr());
    let (sa, sq) = (ea.free_symbols(), eq.free_symbols());
    sa.len() == 1
        && sa == sq
        && sa.iter().next().is_some_and(|s| {
            UniPoly::from_expr(&ea, s)
                .ok()
                .flatten()
                .is_some_and(|u| u.degree() == Some(1))
                && UniPoly::from_expr(&eq, s)
                    .ok()
                    .flatten()
                    .is_some_and(|u| u.degree() == Some(1))
        })
}

fn linear_bound(g: &Guard) -> Option<(SymbolId, RelOp, Rat)> {
    let syms = g.lhs().free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let s = syms.into_iter().next()?;
    let uni = UniPoly::from_expr(g.lhs(), &s).ok().flatten()?;
    if uni.degree() != Some(1) {
        return None;
    }
    let a = uni.coeff(1);
    let root = uni.coeff(0).neg_val().checked_div(&a).ok()?;
    let eff = if a.is_negative() {
        super::ineq_param::flip(g.op())
    } else {
        g.op()
    };
    Some((s, eff, root))
}

fn linear_guards_feasible(guards: &[Guard]) -> bool {
    let mut sym: Option<SymbolId> = None;
    let (mut lo, mut lo_inc, mut hi, mut hi_inc) = (None::<Rat>, false, None::<Rat>, false);
    let (mut eq_val, mut neqs) = (None::<Rat>, Vec::new());
    for g in guards {
        let Some((s, eff, root)) = linear_bound(g) else {
            return true;
        };
        if sym.as_ref().is_some_and(|prev| prev != &s) {
            return true;
        }
        sym = Some(s);
        match eff {
            RelOp::Eq => {
                if eq_val.as_ref().is_some_and(|v| v != &root) {
                    return false;
                }
                eq_val = Some(root);
            }
            RelOp::Neq => neqs.push(root),
            RelOp::Gt if lo.as_ref().is_none_or(|v| &root >= v) => {
                (lo, lo_inc) = (Some(root), false);
            }
            RelOp::Ge if lo.as_ref().is_none_or(|v| &root > v) => {
                (lo, lo_inc) = (Some(root), true);
            }
            RelOp::Lt if hi.as_ref().is_none_or(|v| &root <= v) => {
                (hi, hi_inc) = (Some(root), false);
            }
            RelOp::Le if hi.as_ref().is_none_or(|v| &root < v) => {
                (hi, hi_inc) = (Some(root), true);
            }
            _ => {}
        }
    }
    if let Some(v) = eq_val {
        return !neqs.contains(&v)
            && lo.as_ref().is_none_or(|l| v > *l || (lo_inc && v == *l))
            && hi.as_ref().is_none_or(|h| v < *h || (hi_inc && v == *h));
    }
    match (lo, hi) {
        (Some(l), Some(h)) => l < h || (l == h && lo_inc && hi_inc && !neqs.contains(&l)),
        _ => true,
    }
}

fn affine_single_parameter(poly: &MultiPoly) -> Result<Option<(SymbolId, Rat)>, Unsupported> {
    let mut symbol: Option<SymbolId> = None;
    let (mut linear, mut constant) = (Rat::zero(), Rat::zero());
    for (monomial, coefficient) in poly.terms() {
        match monomial.len() {
            0 => constant = coefficient.clone(),
            1 => {
                let Some((name, exponent)) = monomial.iter().next() else {
                    return Ok(None);
                };
                if *exponent != 1 || symbol.as_ref().is_some_and(|prev| prev != name) {
                    return Ok(None);
                }
                symbol = Some(name.clone());
                linear = coefficient.clone();
            }
            _ => return Ok(None),
        }
    }
    let Some(name) = symbol.filter(|_| !linear.is_zero()) else {
        return Ok(None);
    };
    let root = constant.neg_val().checked_div(&linear).map_err(num_error)?;
    Ok(Some((name, root)))
}

pub(super) fn reduce_under_zero(
    poly: &MultiPoly,
    parameter: &MultiPoly,
) -> Result<MultiPoly, Unsupported> {
    if poly.exact_div_by(parameter)?.is_some() {
        return Ok(MultiPoly::zero());
    }
    match affine_single_parameter(parameter)? {
        Some((symbol, root)) => poly.substitute_var(&symbol, &MultiPoly::constant(root)),
        None => Ok(poly.clone()),
    }
}
