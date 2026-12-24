//! Independent TCB verification for radical-pair (`root_n(A) op root_n(B)`),
//! signed three-sqrt (`sqrt(A)+sqrt(B)-sqrt(C) op 0`), and `sqrt(c + d*|p*x + q|) op k`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, Interval, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ineq_rad_val_verify::{RadVal, sign_rad};
use super::ineq_varbase_verify::{assemble_intervals, intervals_match};
use super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::{eval, exact_eval};

fn nth_root_argument(expr: &Expr) -> Option<(u32, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some((2, &args[0])),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let n = exact_eval::as_int(&args[0])?
                .to_i64()
                .filter(|n| (2..=8).contains(n))?;
            Some((n as u32, &args[1]))
        }
        Expr::Pow(base, exp) => {
            let Expr::Rat(q) = exp.as_ref() else {
                return None;
            };
            let n = q.denom().to_i64().filter(|n| (2..=8).contains(n))?;
            q.numer().is_one().then_some((n as u32, base.as_ref()))
        }
        _ => None,
    }
}

fn build_ivs<F: Fn(&QuadSurd) -> Option<bool>>(
    critical: &[QuadSurd],
    samples: &[QuadSurd],
    check: F,
) -> Option<Vec<Interval>> {
    let cell_ok = samples.iter().map(&check).collect::<Option<Vec<_>>>()?;
    let root_ok = critical.iter().map(&check).collect::<Option<Vec<_>>>()?;
    assemble_intervals(critical, &cell_ok, &root_ok)
}

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        _ => op,
    }
}

fn holds_op(op: RelOp, s: Ordering) -> bool {
    match op {
        RelOp::Lt => s == Ordering::Less,
        RelOp::Le => s != Ordering::Greater,
        RelOp::Gt => s == Ordering::Greater,
        RelOp::Ge => s != Ordering::Less,
        RelOp::Neq => s != Ordering::Equal,
        RelOp::Eq => s == Ordering::Equal,
    }
}

fn has_nonneg_guard(ctx: &VerificationContext<'_>, rad: &Expr) -> bool {
    ctx.active_domain.constraints.iter().any(|c| {
        matches!(c, Constraint::NonNegative(g) | Constraint::Positive(g) if eval::eval_diff_is_zero(g, rad))
    })
}

/// Independently verifies `root_n(A) op root_n(B)`, signed 3-sqrt, and `sqrt(c+d*|px+q|) op k`.
pub(super) fn check_rad_pair_ineq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let expected = expected_intervals(ctx, var)?;
    let matched = expected.len() == claimed.len()
        && expected
            .iter()
            .zip(claimed)
            .all(|(e, g)| intervals_match(e, g));
    Some((!matched).then_some(VerifyFailure::IntervalSignMismatch))
}

/// Independently certifies emptiness for the same radical-pair / sqrt-of-abs classes.
pub(super) fn check_rad_pair_no_solution(problem: &Expr, var: &SymbolId) -> bool {
    expected_intervals_no_ctx(problem, var).is_some_and(|ivs| ivs.is_empty())
}

fn expected_intervals(ctx: &VerificationContext<'_>, var: &SymbolId) -> Option<Vec<Interval>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq {
        return None;
    }
    if let Some((even, al, ar, ivs)) = same_root_pair_intervals(op, left, right, var) {
        if even && (!has_nonneg_guard(ctx, &al) || !has_nonneg_guard(ctx, &ar)) {
            return None;
        }
        return Some(ivs);
    }
    if let Some((a, b, c, ivs)) = three_sqrt_zero_intervals(op, left, right, var) {
        for rad in [&a, &b, &c] {
            if !rad.free_symbols().is_empty() && !has_nonneg_guard(ctx, rad) {
                return None;
            }
        }
        return Some(ivs);
    }
    if let Some((rad, ivs)) = sqrt_linear_abs_intervals(op, left, right, var) {
        if !has_nonneg_guard(ctx, &rad) {
            return None;
        }
        return Some(ivs);
    }
    None
}

fn expected_intervals_no_ctx(problem: &Expr, var: &SymbolId) -> Option<Vec<Interval>> {
    let (op, left, right) = rel_parts(problem)?;
    if op == RelOp::Eq {
        return None;
    }
    if let Some((_, _, _, ivs)) = same_root_pair_intervals(op, left, right, var) {
        return Some(ivs);
    }
    if let Some((_, _, _, ivs)) = three_sqrt_zero_intervals(op, left, right, var) {
        return Some(ivs);
    }
    sqrt_linear_abs_intervals(op, left, right, var).map(|(_, ivs)| ivs)
}

fn same_root_pair_intervals(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(bool, Expr, Expr, Vec<Interval>)> {
    let ((dl, al), (dr, ar)) = (nth_root_argument(left)?, nth_root_argument(right)?);
    if dl != dr || (dl != 2 && dl.is_multiple_of(2)) {
        return None;
    }
    let (pa, pb) = (
        UniPoly::from_expr(al, var).ok()??,
        UniPoly::from_expr(ar, var).ok()??,
    );
    let diff = pa.checked_sub(&pb).ok()?;
    let mut crit = Vec::new();
    for p in [&pa, &pb, &diff] {
        if !p.is_zero() {
            crit.extend(roots_of(p)?);
        }
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let even = dl.is_multiple_of(2);
    let check = |pt: &QuadSurd| -> Option<bool> {
        let (va, vb) = (pa.eval_surd(pt).ok()?, pb.eval_surd(pt).ok()?);
        if even
            && (va.sign_real().ok()? == Ordering::Less || vb.sign_real().ok()? == Ordering::Less)
        {
            return Some(false);
        }
        Some(holds_op(op, va.checked_sub(&vb).ok()?.sign_real().ok()?))
    };
    let ivs = build_ivs(&critical, &samples, check)?;
    Some((even, al.clone(), ar.clone(), ivs))
}

fn signed_sqrt(term: &Expr) -> Option<(bool, Expr)> {
    if let Expr::Func(FuncKind::Sqrt, args) = term
        && args.len() == 1
    {
        return Some((true, args[0].clone()));
    }
    if let Expr::Mul(xs) = term
        && xs.len() == 2
        && exact_eval::constant_rational(&xs[0]) == Some(Rat::from_i64(-1))
        && let Expr::Func(FuncKind::Sqrt, args) = &xs[1]
        && args.len() == 1
    {
        return Some((false, args[0].clone()));
    }
    None
}

fn collect_sqrt_const(
    expr: &Expr,
    sign: i8,
    pos: &mut Vec<Expr>,
    neg: &mut Vec<Expr>,
    c_sum: &mut Rat,
    depth: usize,
) -> Option<()> {
    if depth > 64 {
        return None;
    }
    if let Expr::Add(terms) = expr {
        for t in terms {
            collect_sqrt_const(t, sign, pos, neg, c_sum, depth + 1)?;
        }
        return Some(());
    }
    if let Some(r) = exact_eval::constant_rational(expr) {
        let signed = if sign < 0 { r.neg_val() } else { r };
        *c_sum = c_sum.checked_add(&signed).ok()?;
        return Some(());
    }
    let (is_pos, arg) = signed_sqrt(expr)?;
    let eff_pos = if sign < 0 { !is_pos } else { is_pos };
    if eff_pos {
        pos.push(arg);
    } else {
        neg.push(arg);
    }
    Some(())
}

fn parse_three_sqrt_zero(
    op: RelOp,
    left: &Expr,
    right: &Expr,
) -> Option<(Expr, Expr, Expr, RelOp)> {
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    let mut c_sum = Rat::zero();
    collect_sqrt_const(left, 1, &mut pos, &mut neg, &mut c_sum, 0)?;
    collect_sqrt_const(right, -1, &mut pos, &mut neg, &mut c_sum, 0)?;
    let total_rads = pos.len() + neg.len();
    if total_rads == 2 && !c_sum.is_zero() {
        let c_sq = Expr::Rat(c_sum.checked_mul(&c_sum).ok()?);
        if c_sum.is_positive() {
            pos.push(c_sq);
        } else {
            neg.push(c_sq);
        }
    } else if !(total_rads == 3 && c_sum.is_zero()) {
        return None;
    }
    match (pos.len(), neg.len()) {
        (2, 1) => Some((
            neg.swap_remove(0),
            pos.swap_remove(0),
            pos.swap_remove(0),
            flip_op(op),
        )),
        (1, 2) => Some((
            pos.swap_remove(0),
            neg.swap_remove(0),
            neg.swap_remove(0),
            op,
        )),
        _ => None,
    }
}

fn three_sqrt_zero_intervals(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Expr, Expr, Expr, Vec<Interval>)> {
    let (a, b, c, op_a) = parse_three_sqrt_zero(op, left, right)?;
    let (pa, pb, pc) = (
        UniPoly::from_expr(&a, var).ok()??,
        UniPoly::from_expr(&b, var).ok()??,
        UniPoly::from_expr(&c, var).ok()??,
    );
    let diff = pa.checked_sub(&pb).ok()?.checked_sub(&pc).ok()?;
    let conseq = diff
        .checked_mul(&diff)
        .ok()?
        .checked_sub(
            &pb.checked_mul(&pc)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let mut crit = Vec::new();
    for p in [&pa, &pb, &pc, &conseq] {
        if !p.is_zero() {
            crit.extend(roots_of(p)?);
        }
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let check = |pt: &QuadSurd| -> Option<bool> {
        let (va, vb, vc) = (
            pa.eval_surd(pt).ok()?,
            pb.eval_surd(pt).ok()?,
            pc.eval_surd(pt).ok()?,
        );
        if va.sign_real().ok()? == Ordering::Less
            || vb.sign_real().ok()? == Ordering::Less
            || vc.sign_real().ok()? == Ordering::Less
        {
            return Some(false);
        }
        let v = RadVal {
            a: va.checked_sub(&vb).ok()?.checked_sub(&vc).ok()?,
            b: QuadSurd::from_rat(&Rat::from_i64(-2)),
        };
        Some(sign_rad(&v, &vb.checked_mul(&vc).ok()?).is_some_and(|s| holds_op(op_a, s)))
    };
    let ivs = build_ivs(&critical, &samples, check)?;
    Some((a, b, c, ivs))
}

fn parse_affine_abs(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, UniPoly)> {
    let terms: &[Expr] = match expr {
        Expr::Add(xs) => xs,
        other => core::slice::from_ref(other),
    };
    let mut c = Rat::zero();
    let mut abs_part: Option<(Rat, UniPoly)> = None;
    for t in terms {
        if let Some(r) = exact_eval::constant_rational(t) {
            c = c.checked_add(&r).ok()?;
            continue;
        }
        let (coeff, inner) = scaled_abs(t)?;
        if abs_part.is_some() {
            return None;
        }
        let poly = UniPoly::from_expr(&inner, var).ok()??;
        if poly.degree() != Some(1) {
            return None;
        }
        abs_part = Some((coeff, poly));
    }
    let (d, poly) = abs_part?;
    (!d.is_zero()).then_some((c, d, poly))
}

fn scaled_abs(expr: &Expr) -> Option<(Rat, Expr)> {
    if let Expr::Func(FuncKind::Abs, args) = expr
        && args.len() == 1
    {
        return Some((Rat::one(), args[0].clone()));
    }
    let Expr::Mul(xs) = expr else { return None };
    let mut coeff = Rat::one();
    let mut inner = None;
    for x in xs {
        if let Some(r) = exact_eval::constant_rational(x) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Func(FuncKind::Abs, args) = x
            && args.len() == 1
            && inner.is_none()
        {
            inner = Some(args[0].clone());
        } else {
            return None;
        }
    }
    Some((coeff, inner?))
}

fn sqrt_linear_abs_intervals(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Expr, Vec<Interval>)> {
    let (eff_op, rad, k_expr) = match (nth_root_argument(left), nth_root_argument(right)) {
        (Some((2, r)), None) if right.free_symbols().is_empty() => (op, r, right),
        (None, Some((2, r))) if left.free_symbols().is_empty() => (flip_op(op), r, left),
        _ => return None,
    };
    let k = exact_eval::constant_rational(k_expr)?;
    let (c, d, lin) = parse_affine_abs(rad, var)?;
    let k2 = k.checked_mul(&k).ok()?;
    let mut crit = roots_of(&lin)?;
    for sign in [Rat::one(), Rat::from_i64(-1)] {
        let ds = d.checked_mul(&sign).ok()?;
        let bz = lin
            .checked_scale(&ds)
            .ok()?
            .checked_add(&UniPoly::constant(c.clone()))
            .ok()?;
        crit.extend(roots_of(&bz)?);
        if !k.is_negative() {
            let bk = bz.checked_sub(&UniPoly::constant(k2.clone())).ok()?;
            crit.extend(roots_of(&bk)?);
        }
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let check = |pt: &QuadSurd| -> Option<bool> {
        let lv = lin.eval_surd(pt).ok()?;
        let abs_l = if lv.sign_real().ok()? == Ordering::Less {
            QuadSurd::from_rat(&Rat::zero()).checked_sub(&lv).ok()?
        } else {
            lv
        };
        let u = QuadSurd::from_rat(&c)
            .checked_add(&QuadSurd::from_rat(&d).checked_mul(&abs_l).ok()?)
            .ok()?;
        if u.sign_real().ok()? == Ordering::Less {
            return Some(false);
        }
        let cmp = if k.is_negative() {
            Ordering::Greater
        } else {
            u.checked_sub(&QuadSurd::from_rat(&k2))
                .ok()?
                .sign_real()
                .ok()?
        };
        Some(holds_op(eff_op, cmp))
    };
    let ivs = build_ivs(&critical, &samples, check)?;
    Some((rad.clone(), ivs))
}
