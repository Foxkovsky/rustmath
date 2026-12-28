//! Count solutions of two homogeneous forms by real directions.
//! Only the signs of the scales are needed. The solver's root
//! extraction and matrix projection are outside this check.
use super::ext2::{verify_answer_soundness, verify_back_sub_gate};
use super::{VerificationContext, resultant, substitution::check_count};
use crate::ast::{Expr, RelOp, Step, SymbolId};
use crate::num::Rat;
use crate::poly::{MAX_POLY_DEGREE, MultiPoly, UniPoly};

pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
    rows: &[Expr],
    vars: &[SymbolId; 2],
) -> Option<()> {
    let t = SymbolId::new("t_s");
    if vars.contains(&t) || step.after.free_symbols().iter().any(|s| s != &t) {
        return None;
    }
    let [first, second] = rows else {
        return None;
    };
    let (a, c, d) = form(first, vars)?;
    let (h, k, e) = form(second, vars)?;
    if d != e || (c.is_zero() && k.is_zero()) {
        return None;
    }
    let det = a
        .checked_scale(&k)
        .ok()?
        .checked_sub(&h.checked_scale(&c).ok()?)
        .ok()?;
    // Fix a row with a nonzero right side. On the determinant locus
    // either this row gives a unique scale or the direction is impossible.
    let (a, c) = if c.is_zero() { (h, k) } else { (a, c) };
    let directions = finite_directions(&det, &a)?;
    let claimed = resultant::eq_unipoly(&step.after, &t)?;
    if claimed.monic().ok()? != directions {
        return None;
    }
    match step.rule.as_str() {
        "kernel_eliminate_variable"
            if crate::verify::is_no_op(&step.before, ctx.original_problem)
                && step.args.is_empty() =>
        {
            verify_answer_soundness(ctx, vars)
        }
        "system_nonlinear_solve_reduced" => {
            let mut count = 0;
            let axis = a.coeff(d);
            if det.coeff(d).is_zero() && !axis.is_zero() {
                count = multiplicity(d, c.is_negative() == axis.is_negative());
            }
            for slope in resultant::checked_roots(step, &t, &directions)? {
                let sign = a.eval_surd(&slope).ok()?.sign_real().ok()?;
                if sign.is_eq() {
                    return None;
                }
                count += multiplicity(d, c.is_negative() == sign.is_lt());
            }
            check_count(ctx, count)
        }
        "system_nonlinear_back_sub" => verify_back_sub_gate(ctx, step, vars),
        _ => None,
    }
}

fn multiplicity(d: usize, positive: bool) -> usize {
    if d.is_multiple_of(2) {
        2 * usize::from(positive)
    } else {
        1
    }
}

fn finite_directions(det: &UniPoly, a: &UniPoly) -> Option<UniPoly> {
    det.degree()?;
    let repeated = det.checked_gcd(&det.derivative().ok()?).ok()?;
    let sf = det.checked_div_rem(&repeated).ok()?.0;
    let impossible = sf.checked_gcd(a).ok()?;
    sf.checked_div_rem(&impossible).ok()?.0.monic().ok()
}

fn form(row: &Expr, vars: &[SymbolId; 2]) -> Option<(UniPoly, Rat, usize)> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let p = MultiPoly::from_expr(l)
        .ok()??
        .checked_sub(&MultiPoly::from_expr(r).ok()??)
        .ok()?;
    let c = p
        .terms()
        .get(&Default::default())
        .cloned()
        .unwrap_or_else(Rat::zero)
        .neg_val();
    let h = p.checked_add(&MultiPoly::constant(c.clone())).ok()?;
    let mut degrees = h
        .terms()
        .keys()
        .map(|m| m.values().map(|&v| v as usize).sum::<usize>());
    let d = degrees.next()?;
    if !(2..=MAX_POLY_DEGREE).contains(&d) || degrees.any(|e| e != d) {
        return None;
    }
    let at_one = h.substitute_var(&vars[0], &MultiPoly::one()).ok()?;
    let poly = UniPoly::from_expr(&at_one.to_expr(), &vars[1]).ok()??;
    Some((poly, c, d))
}
