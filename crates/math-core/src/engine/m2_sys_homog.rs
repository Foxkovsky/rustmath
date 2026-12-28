//! Homogeneous binary forms. Use t = y/x and z = x^d, keeping
//! the omitted axis separate. At least one right side must be nonzero.
use crate::ast::{Expr, RelOp, SymbolId};
use crate::canon::{QuadSurd, canon};
use crate::num::Rat;
use crate::poly::{
    MAX_POLY_DEGREE, MultiPoly, UniPoly, algebra_bridge::GraphSearch, factor::real_power_roots,
    planar::Dense,
};

use super::m2_sys_nonlinear_ext2::Tuple;
use super::{kernels::KernelOutcome, m2_sys_resultant};

pub(super) fn solve(problem: &Expr, vars: &[SymbolId]) -> Option<KernelOutcome> {
    let vars: &[SymbolId; 2] = vars.try_into().ok()?;
    let Expr::System(rows) = problem else {
        return None;
    };
    let t = SymbolId::new("t_s");
    if vars.contains(&t) {
        return None;
    }
    let [l, r] = rows.as_slice() else {
        return None;
    };
    let (a, d) = direction(l, vars)?;
    let (b, e) = direction(r, vars)?;
    if d != e || (a.coeff(0).is_zero() && b.coeff(0).is_zero()) {
        return None;
    }
    let forms = [a, b];
    let (projection, proof, slopes) =
        m2_sys_resultant::project(&mut GraphSearch::default(), &forms, &t)?;
    let zero = QuadSurd::from_rat(&Rat::zero());
    let mut tuples = Vec::new();
    if let Some(q) = on_axis(&forms, d)? {
        for y in real_power_roots(&QuadSurd::from_rat(&q), d)? {
            tuples.push(pair(vars, &zero, &y)?);
        }
    }
    for slope in slopes {
        let eq = projection.at(&slope)?;
        let [c, k] = eq.as_slice() else {
            return None;
        };
        let q = zero.checked_sub(c).ok()?.checked_div(k).ok()?;
        if q.is_zero() {
            return None;
        }
        for x in real_power_roots(&q, d)? {
            tuples.push(pair(vars, &x, &x.checked_mul(&slope).ok()?)?);
        }
    }
    tuples.sort();
    Some(super::m2_sys_nonlinear_steps::lift(
        crate::ast::SubProof::eliminated(proof),
        &t,
        vec![],
        vars,
        tuples,
    ))
}

fn pair(vars: &[SymbolId; 2], x: &QuadSurd, y: &QuadSurd) -> Option<Tuple> {
    Some(Tuple::from([
        (vars[0].clone(), canon(&x.to_expr()).ok()?),
        (vars[1].clone(), canon(&y.to_expr()).ok()?),
    ]))
}

// Convert H(x,y)-c to H(1,t) z - c. The original degree is
// independent of the degree of the coefficient at t.
fn direction(row: &Expr, vars: &[SymbolId; 2]) -> Option<(Dense, u32)> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let p = MultiPoly::from_expr(l)
        .ok()??
        .checked_sub(&MultiPoly::from_expr(r).ok()??)
        .ok()?;
    let mut c = Rat::zero();
    let mut d = 0;
    let mut h = Vec::new();
    for (m, k) in p.terms() {
        if m.is_empty() {
            c = k.clone();
            continue;
        }
        if m.keys().any(|s| !vars.contains(s)) {
            return None;
        }
        let j = m.get(&vars[1]).copied().unwrap_or(0);
        let deg = j.checked_add(m.get(&vars[0]).copied().unwrap_or(0))?;
        if !(2..=MAX_POLY_DEGREE).contains(&(deg as usize)) || (d != 0 && d != deg) {
            return None;
        }
        d = deg;
        h.resize(d as usize + 1, Rat::zero());
        h[j as usize] = k.clone();
    }
    (d > 0).then_some((
        Dense::from_coeffs(vec![UniPoly::constant(c), UniPoly::from_coeffs(h).ok()?]),
        d,
    ))
}

fn on_axis(rows: &[Dense], d: u32) -> Option<Option<Rat>> {
    let mut result = None;
    for row in rows {
        let a = row.coeff(1).coeff(d as usize);
        let c = row.coeff(0).coeff(0).neg_val();
        if a.is_zero() {
            if !c.is_zero() {
                return Some(None);
            }
        } else {
            let value = c.checked_div(&a).ok()?;
            if result.as_ref().is_some_and(|p| *p != value) {
                return Some(None);
            }
            result = Some(value);
        }
    }
    result.map(Some)
}
