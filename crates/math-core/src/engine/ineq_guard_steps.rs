//! Show the exact reductions between collecting the domain and testing signs.
use super::{C, Expr, Rat, RelOp, SymbolId, cells};
use crate::ast::StepKind;
use crate::engine::{ineq_steps_build::preserved, kernels::KernelStep, poly_extract::rat_expr};
use crate::poly::unipoly::{coordinate::zero, sign::commensurable};
type Line = (Option<&'static str>, KernelStep);

fn transform(rule: &'static str, after: Expr) -> Line {
    (
        Some(rule),
        KernelStep {
            after,
            obligation: preserved(),
            args: vec![],
            kind: StepKind::Transform,
            rule: Some(rule),
            detail: None,
            substeps: vec![],
        },
    )
}

pub(super) fn append(steps: &mut Vec<Line>, problem: &Expr, c: &C, var: &SymbolId) -> Option<()> {
    let (reduced, _) = zero::reduce(problem)?;
    if reduced == *problem {
        return None;
    }
    steps.push(transform("ineq_nonzero_power", reduced.clone()));
    let Expr::Rel(op, l, r) = &reduced else {
        return None;
    };
    match c {
        C::Ratio(..) if !reduced.free_symbols().is_empty() => {
            let Some(parts) = commensurable(l, r) else {
                return Some(());
            };
            let Some((powers, indices)) = compare(*op, parts) else {
                return Some(());
            };
            if powers != reduced
                && crate::display_ast::expr_to_display(&powers)
                    != crate::display_ast::expr_to_display(&reduced)
            {
                steps.push(transform("ineq_common_base", powers));
            }
            steps.push(transform("ineq_exp_compare_exponents", indices));
        }
        C::Reciprocal(a, b, k)
            if a.coeff(0).is_positive() && cells::roots_of(a).is_ok_and(|v| v.is_empty()) =>
        {
            let squared = rat_expr(&k.checked_pow(2).ok()?);
            let lhs = Expr::pow(a.to_expr(var), Expr::int(2));
            let rhs = Expr::mul(vec![squared, b.to_expr(var)]);
            let difference = a
                .checked_mul(a)
                .ok()?
                .checked_sub(&b.checked_scale(&k.checked_pow(2).ok()?).ok()?)
                .ok()?;
            steps.push(transform("ineq_square_positive", Expr::rel(*op, lhs, rhs)));
            steps.push(transform(
                "kernel_combine_like_terms",
                Expr::rel(*op, difference.to_expr(var), Expr::int(0)),
            ));
        }
        _ => {}
    }
    Some(())
}

fn compare(op: RelOp, parts: [(Rat, i64, Expr); 2]) -> Option<(Expr, Expr)> {
    let [(a, p, u), (b, q, v)] = parts;
    let (raw, k) = if p != 0 { (a, p) } else { (b, q) };
    let base = if k < 0 {
        raw.checked_recip().ok()?
    } else {
        raw
    };
    let root = if k.unsigned_abs() == 1 {
        base
    } else {
        crate::canon::eval::exact_nth_root_rat(&base, u32::try_from(k.unsigned_abs()).ok()?)
            .ok()??
    };
    let scaled = |k, t: Expr| match k {
        0 => Expr::int(0),
        1 => t,
        _ if t == Expr::int(1) => Expr::int(k),
        _ => Expr::mul(vec![Expr::int(k), t]),
    };
    let x = scaled(p, u);
    let y = scaled(q, v);
    let pow = |e: &Expr| Expr::pow(rat_expr(&root), e.clone());
    Some((Expr::rel(op, pow(&x), pow(&y)), Expr::rel(op, x, y)))
}
