//! Independent TCB verifier for Family C1 (part 1): O3 (weighted AM-GM power), O4 (2D `abs` LP dual),
//! and O9 (`min2`/`max2` inequalities).
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Confidence, Endpoint, Expr, Interval, Obligation, RelOp, Step, StepKind,
    SymbolId, VerifyFailure,
};

use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::sturm;
use super::common::{
    v_cmp, v_const_eq, v_diff, v_func_args, v_intersect_ivs, v_intervals_equal, v_sub_one,
    v_union_ivs,
};

pub(super) use crate::ast::optimization::OptKind as VOptKind;

/// Checks Family C1 (part 1) optimization and `min2`/`max2` inequality steps.
pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    if let Some(res) = check_minmax2_ineq(ctx, step) {
        return Some(res);
    }
    if step.obligation != Obligation::ExprIdentity || step.before != *ctx.original_problem {
        return None;
    }
    let Some(Answer::Expr(ans)) = ctx.answer else {
        return None;
    };
    if ans != &step.after {
        return None;
    }
    if super::opt_cs_v::check_two_circle_cs(ctx.original_problem, ans)
        || super::opt_bound_v::check_amgm_pow_opt(ctx.original_problem, ans, &step.args)
        || super::opt_bound_v::check_abs_2d_opt(ctx.original_problem, ans, &step.args)
    {
        return Some(Ok(Confidence::Proved));
    }
    None
}

fn check_minmax2_ineq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::Rel(op, l, r) = ctx.original_problem else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    let (is_min, [a, b], [c, d]) = if let (Some(la), Some(ra)) =
        (v_func_args(l, "min2", 2), v_func_args(r, "min2", 2))
    {
        (true, [&la[0], &la[1]], [&ra[0], &ra[1]])
    } else if let (Some(la), Some(ra)) = (v_func_args(l, "max2", 2), v_func_args(r, "max2", 2)) {
        (false, [&la[0], &la[1]], [&ra[0], &ra[1]])
    } else {
        return None;
    };
    if step.kind != StepKind::Conclusion || step.before != step.after {
        return Some(Err(VerifyFailure::IntervalSignMismatch));
    }
    let syms = ctx.original_problem.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let claimed_ivs: Vec<Interval> = match ctx.answer {
        Some(Answer::IntervalSet { var: av, intervals }) if av == &var => intervals.clone(),
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => Vec::new(),
        _ => return Some(Err(VerifyFailure::IntervalSignMismatch)),
    };
    let ok = verify_minmax2_ivs(&var, *op, is_min, [a, b, c, d], &claimed_ivs);
    Some(if ok {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::IntervalSignMismatch)
    })
}

fn verify_minmax2_ivs(
    var: &SymbolId,
    op: RelOp,
    is_min: bool,
    exprs: [&Expr; 4],
    claimed: &[Interval],
) -> bool {
    let [a, b, c, d] = exprs;
    let mut polys = Vec::with_capacity(4);
    for (x, y) in [(a, c), (a, d), (b, c), (b, d)] {
        let Ok(Some(p)) = UniPoly::from_expr(&v_diff(x, y), var) else {
            return false;
        };
        polys.push(p);
    }
    let Some(expected_crits) = collect_minmax2_crits(&polys, var, claimed) else {
        return false;
    };
    let iv_for = |p: &UniPoly| sign_chart_from_roots(p, var, op, &expected_crits);
    let left_or = (is_min && matches!(op, RelOp::Lt | RelOp::Le))
        || (!is_min && matches!(op, RelOp::Gt | RelOp::Ge));
    let (Some(i_ac), Some(i_ad), Some(i_bc), Some(i_bd)) = (
        iv_for(&polys[0]),
        iv_for(&polys[1]),
        iv_for(&polys[2]),
        iv_for(&polys[3]),
    ) else {
        return false;
    };
    let (Some(b1), Some(b2)) = (
        if left_or {
            v_intersect_ivs(&i_ac, &i_ad)
        } else {
            v_intersect_ivs(&i_ac, &i_bc)
        },
        if left_or {
            v_intersect_ivs(&i_bc, &i_bd)
        } else {
            v_intersect_ivs(&i_ad, &i_bd)
        },
    ) else {
        return false;
    };
    let mut comb = b1;
    comb.extend(b2);
    v_union_ivs(comb).is_some_and(|exp| v_intervals_equal(claimed, &exp))
}

fn collect_minmax2_crits(
    polys: &[UniPoly],
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Vec<Expr>> {
    let mut crit: Vec<Expr> = Vec::new();
    for iv in claimed {
        for ep in [iv.lower().endpoint(), iv.upper().endpoint()] {
            if let Endpoint::Finite(e) = ep {
                if !e.free_symbols().is_empty() {
                    return None;
                }
                if !crit.iter().any(|p| v_const_eq(p, e)) {
                    crit.push(e.clone());
                }
            }
        }
    }
    let mut expected = Vec::new();
    for p in polys {
        for r in collect_verified_roots(p, var, &crit)? {
            insert_distinct(&mut expected, r)?;
        }
    }
    Some(expected)
}

/// Equality failure is not evidence that two expressions denote
/// different numbers. Count a point only after proving how it orders.
fn insert_distinct(points: &mut Vec<Expr>, value: Expr) -> Option<()> {
    for (i, p) in points.iter().enumerate() {
        match v_cmp(&value, p)? {
            Ordering::Less => {
                points.insert(i, value);
                return Some(());
            }
            Ordering::Equal => return Some(()),
            Ordering::Greater => {}
        }
    }
    points.push(value);
    Some(())
}

fn collect_verified_roots(p: &UniPoly, var: &SymbolId, hints: &[Expr]) -> Option<Vec<Expr>> {
    let count = sturm::real_root_count(p).ok()?;
    if count == 0 {
        return Some(vec![]);
    }
    let expr = p.to_expr(var);
    let mut found = Vec::new();
    for point in hints {
        if v_const_eq(&v_sub_one(&expr, var, point), &Expr::int(0)) {
            insert_distinct(&mut found, point.clone())?;
        }
    }
    if found.len() < count {
        for r in crate::verify::interval_roots::known_cuts(p)? {
            if !p.eval_surd(&r).ok()?.is_zero() {
                return None;
            }
            insert_distinct(&mut found, r.to_expr())?;
        }
    }
    (found.len() == count).then_some(found)
}

fn sign_chart_from_roots(
    p: &UniPoly,
    var: &SymbolId,
    op: RelOp,
    all_pts: &[Expr],
) -> Option<Vec<Interval>> {
    let pe = p.to_expr(var);
    let mut out = Vec::new();
    let n = all_pts.len();
    for idx in 0..=n {
        let sample = chart_sample_pt(idx, all_pts);
        let ord = v_cmp(&v_sub_one(&pe, var, &sample), &Expr::int(0))?;
        let ok = match op {
            RelOp::Lt | RelOp::Le => ord == Ordering::Less,
            RelOp::Gt | RelOp::Ge => ord == Ordering::Greater,
            _ => false,
        };
        if ok {
            let lo = if idx == 0 {
                crate::ast::Bound::neg_inf()
            } else {
                crate::ast::Bound::open(all_pts[idx - 1].clone())
            };
            let hi = if idx == n {
                crate::ast::Bound::pos_inf()
            } else {
                crate::ast::Bound::open(all_pts[idx].clone())
            };
            out.push(Interval::new(lo, hi).ok()?);
        }
    }
    if matches!(op, RelOp::Le | RelOp::Ge) {
        for pt in all_pts {
            let ord = v_cmp(&v_sub_one(&pe, var, pt), &Expr::int(0))?;
            let ok = (op == RelOp::Le && ord != Ordering::Greater)
                || (op == RelOp::Ge && ord != Ordering::Less);
            if ok {
                out.push(Interval::point(pt.clone()));
            }
        }
    }
    v_union_ivs(out)
}

fn chart_sample_pt(idx: usize, all_pts: &[Expr]) -> Expr {
    let n = all_pts.len();
    if n == 0 {
        Expr::int(0)
    } else if idx == 0 {
        Expr::add(vec![all_pts[0].clone(), Expr::int(-1)])
    } else if idx == n {
        Expr::add(vec![all_pts[n - 1].clone(), Expr::int(1)])
    } else {
        Expr::mul(vec![
            Expr::rat(1, 2),
            Expr::add(vec![all_pts[idx - 1].clone(), all_pts[idx].clone()]),
        ])
    }
}
