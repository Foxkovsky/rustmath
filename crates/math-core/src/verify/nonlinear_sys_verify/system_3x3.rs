//! Independent TCB completeness and step verification for 3x3 nonlinear systems:
//! - Pairwise-product systems: `x*y = a, y*z = b, z*x = c` (`a, b, c != 0`)
//! - Vieta elementary-symmetric systems: `x+y+z = s1, xy+yz+zx = s2, xyz = s3`
//! - 2-linear + 1-nonlinear systems via exact 2x2 linear elimination.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, BaseSet, CalcKind, Expr, RelOp, Step, StepDetail, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;
use crate::verify::{domain_check, rational_eval, sturm};

use super::{VerificationContext, equations, residual, substitute};

/// Independently verifies step structure and completeness for any 3x3 nonlinear system.
pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    let [x, y, z] = ctx.target_vars else {
        return None;
    };
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    let eqs = equations(ctx.original_problem).ok()?;
    if eqs.len() != 3 {
        return None;
    }
    if let Some((expected_poly, expected_count)) = parse_special_3x3(x, y, z, eqs) {
        return verify_reduced(ctx, step, x, &expected_poly, expected_count, true);
    }
    verify_two_linear_3x3(ctx, step, [x, y, z], eqs)
}

fn verify_reduced(
    ctx: &VerificationContext<'_>,
    step: &Step,
    var: &SymbolId,
    expected_poly: &UniPoly,
    expected_count: usize,
    require_intrinsic_domain: bool,
) -> Option<()> {
    if require_intrinsic_domain
        && !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem)
    {
        return None;
    }
    let Expr::Rel(RelOp::Eq, lhs, rhs) = &step.after else {
        return None;
    };
    if **rhs != Expr::int(0) {
        return None;
    }
    let shown = UniPoly::from_expr(lhs, var).ok()??;
    if shown.is_zero() || shown.monic().ok()? != expected_poly.monic().ok()? {
        return None;
    }
    super::substitution::check_count(ctx, expected_count)?;
    match step.rule.as_str() {
        "sys_nonlinear_symmetric"
        | "sys_nonlinear_subst"
        | "sys_nonlinear_no_solution"
        | "sys_nonlinear_elim"
            if crate::verify::is_no_op(&step.before, ctx.original_problem)
                && step.args.is_empty() =>
        {
            Some(())
        }
        "system_nonlinear_solve_reduced" => {
            if step.before != step.after || step.args != [Expr::Symbol(var.clone())] {
                return None;
            }
            if step.detail.is_some() {
                super::substitution::check_roots(step, var, expected_poly)
            } else {
                (expected_count == 0).then_some(())
            }
        }
        "system_nonlinear_back_sub" if step.before == step.after && step.args.is_empty() => {
            let Some(Answer::SolutionTuples { tuples, .. }) = ctx.answer else {
                return None;
            };
            check_3x3_tuple_lines(step, tuples)
        }
        _ => None,
    }
}

fn check_3x3_tuple_lines(step: &Step, tuples: &[BTreeMap<SymbolId, Expr>]) -> Option<()> {
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        return None;
    };
    let expected_lines = 3 * tuples.len().min(6);
    if lines.len() != expected_lines {
        return None;
    }
    for (i, (tuple, chunk)) in tuples
        .iter()
        .take(6)
        .zip(lines.as_chunks::<3>().0)
        .enumerate()
    {
        for ((var, value), line) in tuple.iter().zip(chunk) {
            let name = Expr::Symbol(SymbolId::new(format!("{var}_{}", i + 1)));
            if line.lhs.as_ref() != Some(&name)
                || line.kind != CalcKind::ExprChain
                || line.var.is_some()
                || line.formula.is_some()
                || line.chain.last() != Some(value)
            {
                return None;
            }
        }
    }
    Some(())
}

fn parse_special_3x3(
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    eqs: &[Expr],
) -> Option<(UniPoly, usize)> {
    let polys: Vec<MultiPoly> = eqs
        .iter()
        .map(|eq| MultiPoly::from_expr(&residual(eq)).ok().flatten())
        .collect::<Option<Vec<_>>>()?;
    if polys.len() != 3 {
        return None;
    }
    parse_pairwise_3x3(x, y, z, &polys).or_else(|| parse_vieta_3x3(x, y, z, &polys))
}

fn parse_pairwise_3x3(
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    polys: &[MultiPoly],
) -> Option<(UniPoly, usize)> {
    let pair_val = |p: &MultiPoly, a: &SymbolId, b: &SymbolId| -> Option<Rat> {
        let mut key = BTreeMap::new();
        key.insert(a.clone(), 1u32);
        key.insert(b.clone(), 1u32);
        let coeff = p.terms().get(&key)?;
        if coeff.is_zero() {
            return None;
        }
        let c = p.terms().get(&BTreeMap::new()).cloned().unwrap_or_default();
        if p.terms().len() != 1 + usize::from(!c.is_zero()) {
            return None;
        }
        c.neg_val().checked_div(coeff).ok()
    };
    let (mut ab, mut bc, mut ca) = (None, None, None);
    for p in polys {
        if let Some(v) = pair_val(p, x, y)
            && ab.is_none()
        {
            ab = Some(v);
        } else if let Some(v) = pair_val(p, y, z)
            && bc.is_none()
        {
            bc = Some(v);
        } else if let Some(v) = pair_val(p, z, x)
            && ca.is_none()
        {
            ca = Some(v);
        } else {
            return None;
        }
    }
    let (a, b, c) = (ab?, bc?, ca?);
    if a.is_zero() || b.is_zero() || c.is_zero() {
        return None;
    }
    let x_sq = a.checked_mul(&c).ok()?.checked_div(&b).ok()?;
    let poly = UniPoly::from_coeffs(vec![x_sq.neg_val(), Rat::zero(), Rat::one()]).ok()?;
    let count = if x_sq.is_positive() { 2 } else { 0 };
    Some((poly, count))
}

fn parse_vieta_3x3(
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    polys: &[MultiPoly],
) -> Option<(UniPoly, usize)> {
    let (s1, s2, s3) = extract_vieta_s123(x, y, z, polys)?;
    let cubic =
        UniPoly::from_coeffs(vec![s3.neg_val(), s2.clone(), s1.neg_val(), Rat::one()]).ok()?;
    let disc = cubic_discriminant(&s1, &s2, &s3)?;
    let distinct = sturm::real_root_count(&cubic).ok()?;
    let count = vieta_expected_count(&s1, &s2, &s3, &disc, distinct)?;
    Some((cubic, count))
}

fn extract_vieta_s123(
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    polys: &[MultiPoly],
) -> Option<(Rat, Rat, Rat)> {
    let m = |pairs: &[(&SymbolId, u32)]| -> BTreeMap<SymbolId, u32> {
        pairs.iter().map(|(v, p)| ((*v).clone(), *p)).collect()
    };
    let e1 = [m(&[(x, 1)]), m(&[(y, 1)]), m(&[(z, 1)])];
    let e2 = [
        m(&[(x, 1), (y, 1)]),
        m(&[(y, 1), (z, 1)]),
        m(&[(z, 1), (x, 1)]),
    ];
    let e3 = [m(&[(x, 1), (y, 1), (z, 1)])];
    let sum_val = |p: &MultiPoly, keys: &[BTreeMap<SymbolId, u32>]| -> Option<Rat> {
        let lead = p.terms().get(&keys[0])?;
        if lead.is_zero() || keys[1..].iter().any(|k| p.terms().get(k) != Some(lead)) {
            return None;
        }
        let c = p.terms().get(&BTreeMap::new()).cloned().unwrap_or_default();
        if p.terms().len() != keys.len() + usize::from(!c.is_zero()) {
            return None;
        }
        c.neg_val().checked_div(lead).ok()
    };
    let (mut s1, mut s2, mut s3) = (None, None, None);
    for p in polys {
        if let Some(v) = sum_val(p, &e1)
            && s1.is_none()
        {
            s1 = Some(v);
        } else if let Some(v) = sum_val(p, &e2)
            && s2.is_none()
        {
            s2 = Some(v);
        } else if let Some(v) = sum_val(p, &e3)
            && s3.is_none()
        {
            s3 = Some(v);
        } else {
            return None;
        }
    }
    Some((s1?, s2?, s3?))
}

fn vieta_expected_count(
    s1: &Rat,
    s2: &Rat,
    s3: &Rat,
    disc: &Rat,
    distinct: usize,
) -> Option<usize> {
    if disc.is_negative() {
        return (distinct == 1).then_some(0);
    }
    if disc.is_positive() {
        return (distinct == 3).then_some(6);
    }
    // Discriminant == 0: triple root iff s1^2 = 3*s2 and s1^3 = 27*s3.
    let s1_sq = s1.checked_mul(s1).ok()?;
    let three_s2 = Rat::from_i64(3).checked_mul(s2).ok()?;
    let s1_cu = s1_sq.checked_mul(s1).ok()?;
    let twenty_seven_s3 = Rat::from_i64(27).checked_mul(s3).ok()?;
    if s1_sq == three_s2 && s1_cu == twenty_seven_s3 {
        (distinct == 1).then_some(1)
    } else {
        (distinct == 2).then_some(3)
    }
}

fn cubic_discriminant(s1: &Rat, s2: &Rat, s3: &Rat) -> Option<Rat> {
    let b2 = s1.checked_mul(s1).ok()?;
    let c2 = s2.checked_mul(s2).ok()?;
    let t1 = b2.checked_mul(&c2).ok()?;
    let t2 = Rat::from_i64(4)
        .checked_mul(&c2)
        .and_then(|v| v.checked_mul(s2))
        .ok()?;
    let t3 = Rat::from_i64(4)
        .checked_mul(&b2)
        .and_then(|v| v.checked_mul(s1))
        .and_then(|v| v.checked_mul(s3))
        .ok()?;
    let t4 = Rat::from_i64(27)
        .checked_mul(s3)
        .and_then(|v| v.checked_mul(s3))
        .ok()?;
    let t5 = Rat::from_i64(18)
        .checked_mul(s1)
        .and_then(|v| v.checked_mul(s2))
        .and_then(|v| v.checked_mul(s3))
        .ok()?;
    t1.checked_sub(&t2)
        .and_then(|v| v.checked_sub(&t3))
        .and_then(|v| v.checked_sub(&t4))
        .and_then(|v| v.checked_add(&t5))
        .ok()
}

fn verify_two_linear_3x3(
    ctx: &VerificationContext<'_>,
    step: &Step,
    vars: [&SymbolId; 3],
    eqs: &[Expr],
) -> Option<()> {
    let linear_idx: Vec<usize> = (0..3)
        .filter(|&i| super::linear(&residual(&eqs[i]), &vars.map(Clone::clone)))
        .collect();
    if linear_idx.len() != 2 {
        return None;
    }
    let target = (0..3).find(|i| !linear_idx.contains(i))?;
    let rows = [
        linear_coeffs(&residual(&eqs[linear_idx[0]]), vars)?,
        linear_coeffs(&residual(&eqs[linear_idx[1]]), vars)?,
    ];
    let after_syms = step.after.free_symbols();
    let free = (0..3)
        .filter(|&i| after_syms.is_empty() || after_syms.contains(vars[i]))
        .find(|&i| {
            let pivots: Vec<usize> = (0..3).filter(|&j| j != i).collect();
            affine_solve(&rows, pivots[0], pivots[1], i, vars[i]).is_some()
        })?;
    let pivots: Vec<usize> = (0..3).filter(|&i| i != free).collect();
    let (p0, p1) = (pivots[0], pivots[1]);
    let (a0, a1) = affine_solve(&rows, p0, p1, free, vars[free])?;
    let mut bindings = BTreeMap::new();
    bindings.insert(vars[p0].clone(), a0);
    bindings.insert(vars[p1].clone(), a1);
    let replaced = substitute(&eqs[target], &bindings);
    domain_check::check_domain(ctx.active_domain, &replaced, &step.after).ok()?;
    let Expr::Rel(RelOp::Eq, l, r) = &replaced else {
        return None;
    };
    let (n, d) = rational_eval::univariate_fraction(l, r, vars[free])?;
    let gcd = n.checked_gcd(&d).ok()?;
    let numer = n.checked_div_rem(&gcd).ok()?.0;
    if numer.is_zero() {
        return None;
    }
    let mut allowed = sturm::square_free_part(&numer).ok()?;
    let mut guards = std::collections::BTreeSet::new();
    domain_check::collect_required(&replaced, BaseSet::Real, &mut guards);
    for g in guards {
        let crate::ast::Constraint::NonZero(expr) = g else {
            return None;
        };
        let (factor, _) = rational_eval::univariate_fraction(&expr, &Expr::int(0), vars[free])?;
        let excl = allowed.checked_gcd(&factor).ok()?;
        allowed = allowed.checked_div_rem(&excl).ok()?.0;
    }
    let count = sturm::real_root_count(&allowed).ok()?;
    verify_reduced(ctx, step, vars[free], &numer, count, false)
}

fn linear_coeffs(expr: &Expr, vars: [&SymbolId; 3]) -> Option<[Rat; 4]> {
    let poly = MultiPoly::from_expr(expr).ok()??;
    let mut row = [Rat::zero(), Rat::zero(), Rat::zero(), Rat::zero()];
    for (monomial, coeff) in poly.terms() {
        let mut slot = None;
        for (v, pow) in monomial {
            if *pow != 1 {
                return None;
            }
            let idx = vars.iter().position(|t| *t == v)?;
            if slot.replace(idx).is_some() {
                return None;
            }
        }
        let idx = slot.unwrap_or(3);
        row[idx] = row[idx].checked_add(coeff).ok()?;
    }
    Some(row)
}

fn affine_solve(
    rows: &[[Rat; 4]; 2],
    p0: usize,
    p1: usize,
    free: usize,
    free_var: &SymbolId,
) -> Option<(Expr, Expr)> {
    let det = rows[0][p0]
        .checked_mul(&rows[1][p1])
        .ok()?
        .checked_sub(&rows[0][p1].checked_mul(&rows[1][p0]).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let build = |s_num: Rat, c_num: Rat| -> Option<Expr> {
        let s = s_num.checked_div(&det).ok()?;
        let c = c_num.checked_div(&det).ok()?;
        let mut terms = Vec::new();
        if !s.is_zero() {
            terms.push(Expr::mul(vec![
                Expr::Rat(s),
                Expr::Symbol(free_var.clone()),
            ]));
        }
        if !c.is_zero() || terms.is_empty() {
            terms.push(Expr::Rat(c));
        }
        Some(if terms.len() == 1 {
            terms.remove(0)
        } else {
            Expr::add(terms)
        })
    };
    let rhs0_s = rows[0][free].neg_val();
    let rhs1_s = rows[1][free].neg_val();
    let rhs0_c = rows[0][3].neg_val();
    let rhs1_c = rows[1][3].neg_val();
    let e0 = build(
        rhs0_s
            .checked_mul(&rows[1][p1])
            .ok()?
            .checked_sub(&rows[0][p1].checked_mul(&rhs1_s).ok()?)
            .ok()?,
        rhs0_c
            .checked_mul(&rows[1][p1])
            .ok()?
            .checked_sub(&rows[0][p1].checked_mul(&rhs1_c).ok()?)
            .ok()?,
    )?;
    let e1 = build(
        rows[0][p0]
            .checked_mul(&rhs1_s)
            .ok()?
            .checked_sub(&rhs0_s.checked_mul(&rows[1][p0]).ok()?)
            .ok()?,
        rows[0][p0]
            .checked_mul(&rhs1_c)
            .ok()?
            .checked_sub(&rhs0_c.checked_mul(&rows[1][p0]).ok()?)
            .ok()?,
    )?;
    Some((e0, e1))
}
