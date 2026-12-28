//! Trig polynomial interpolation, family enumeration, and root-set optimization
//! helpers for `opt_v43`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, Opts, PeriodicFamily, RelOp,
    SubProof, SubProofRole, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
pub(super) use crate::canon::surd::angles::trig_eq_families;
use crate::num::{Int, Rat};
use crate::verify::{constant_expr_surd, domain_check_substitute, trig_v43_interval_verify};

use super::helpers::{contains_const, eval_clean, surd_poly_roots_in_unit};
use super::parse::{OptKind, parse_root_set_opt};

pub(super) fn extract_trig_poly(
    expr: &Expr,
    var: &SymbolId,
    kind: FuncKind,
    freq: &Rat,
) -> Option<Vec<QuadSurd>> {
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let pts = match kind {
        FuncKind::Sin => {
            let sixth = Rat::new(Int::one(), Int::from_i64(6)).ok()?;
            [
                Rat::zero(),
                sixth.clone(),
                sixth.neg_val(),
                half.clone(),
                half.neg_val(),
            ]
        }
        FuncKind::Cos => {
            let third = Rat::new(Int::one(), Int::from_i64(3)).ok()?;
            let two_thirds = Rat::new(Int::from_i64(2), Int::from_i64(3)).ok()?;
            [Rat::zero(), third, two_thirds, half, Rat::one()]
        }
        _ => return None,
    };
    let mut samples = Vec::new();
    for p in &pts[..4] {
        samples.push(sample_trig_pair(expr, var, kind, freq, p)?);
    }
    let coeffs = interpolate_cubic(&samples)?;
    let (u5, y5) = sample_trig_pair(expr, var, kind, freq, &pts[4])?;
    (eval_surd_poly(&coeffs, &u5).ok() == Some(y5)).then_some(coeffs)
}

fn sample_trig_pair(
    expr: &Expr,
    var: &SymbolId,
    kind: FuncKind,
    freq: &Rat,
    p: &Rat,
) -> Option<(QuadSurd, QuadSurd)> {
    let x_val = trig_v43_interval_verify::pi_mul(p.checked_div(freq).ok()?);
    let u_expr = Expr::func(kind, vec![trig_v43_interval_verify::pi_mul(p.clone())]);
    let u_val = constant_expr_surd(&trig_v43_interval_verify::simplify_const(&u_expr, 0))?;
    let fx =
        trig_v43_interval_verify::simplify_const(&domain_check_substitute(expr, var, &x_val), 0);
    Some((u_val, constant_expr_surd(&fx)?))
}

fn interpolate_cubic(pts: &[(QuadSurd, QuadSurd)]) -> Option<Vec<QuadSurd>> {
    let n = pts.len();
    let mut total = vec![QuadSurd::from_rat(&Rat::zero()); n];
    for i in 0..n {
        let mut basis = vec![QuadSurd::from_rat(&Rat::one())];
        let mut denom = QuadSurd::from_rat(&Rat::one());
        for j in 0..n {
            if i == j {
                continue;
            }
            denom = denom
                .checked_mul(&pts[i].0.checked_sub(&pts[j].0).ok()?)
                .ok()?;
            let neg_xj = QuadSurd::from_rat(&Rat::zero())
                .checked_sub(&pts[j].0)
                .ok()?;
            let mut next = vec![QuadSurd::from_rat(&Rat::zero()); basis.len() + 1];
            for (k, c) in basis.iter().enumerate() {
                next[k] = next[k].checked_add(&c.checked_mul(&neg_xj).ok()?).ok()?;
                next[k + 1] = next[k + 1].checked_add(c).ok()?;
            }
            basis = next;
        }
        let scale = pts[i].1.checked_div(&denom).ok()?;
        for (k, c) in basis.into_iter().enumerate() {
            total[k] = total[k].checked_add(&c.checked_mul(&scale).ok()?).ok()?;
        }
    }
    while total.len() > 1 && total.last().is_some_and(QuadSurd::is_zero) {
        total.pop();
    }
    Some(total)
}

fn eval_surd_poly(coeffs: &[QuadSurd], u: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for c in coeffs.iter().rev() {
        total = total.checked_mul(u)?.checked_add(c)?;
    }
    Ok(total)
}

pub(super) fn extremize_surd_poly_on_unit(
    coeffs: &[QuadSurd],
    is_min: bool,
) -> Option<(QuadSurd, QuadSurd)> {
    let mut cands = vec![
        QuadSurd::from_rat(&Rat::from_i64(-1)),
        QuadSurd::from_rat(&Rat::one()),
    ];
    if coeffs.len() >= 2 {
        let deriv: Vec<QuadSurd> = coeffs
            .iter()
            .enumerate()
            .skip(1)
            .map(|(k, c)| {
                c.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(k as i64)))
                    .ok()
            })
            .collect::<Option<_>>()?;
        cands.extend(surd_poly_roots_in_unit(&deriv)?);
    }
    let mut best: Option<(QuadSurd, QuadSurd)> = None;
    for u in cands {
        let fv = eval_surd_poly(coeffs, &u).ok()?;
        let better = match &best {
            None => true,
            Some((bv, _)) => {
                let ord = fv.cmp_real(bv).ok()?;
                if is_min {
                    ord == Ordering::Less
                } else {
                    ord == Ordering::Greater
                }
            }
        };
        if better {
            best = Some((fv, u));
        }
    }
    best
}

pub(super) fn enumerate_trig_in_closed(
    kind: FuncKind,
    freq: &Rat,
    u_roots: &[QuadSurd],
    lo: &Expr,
    hi: &Expr,
) -> Option<Vec<Expr>> {
    let mut out = Vec::new();
    for u in u_roots {
        for (base, per_pi) in trig_eq_families(kind, freq, u)? {
            let per = trig_v43_interval_verify::pi_mul(per_pi);
            let (first, last) = trig_v43_interval_verify::point_shifts(&base, &per, lo, true, hi)?;
            for k in first..=last {
                let p = eval_clean(&trig_v43_interval_verify::shift_raw(&base, &per, k));
                if !contains_const(&out, &p) {
                    out.push(p);
                }
            }
        }
    }
    Some(out)
}

/// Solves root-set optimization (`opt_min(set_builder(x in R, eq))`, `opt_argmin(eq, |x - c|)`).
pub(super) fn solve_root_set_opt(
    problem: &Expr,
    opts: &Opts,
) -> Result<Option<(Expr, SubProof)>, Unsupported> {
    let Some((kind, var, eq, center, filters)) = parse_root_set_opt(problem) else {
        return Ok(None);
    };
    let Ok((sub_sol, _)) = super::super::api::solve_with_report(&eq, opts) else {
        return Ok(None);
    };
    if sub_sol.confidence != Confidence::Proved || sub_sol.domain.base_set != BaseSet::Real {
        return Ok(None);
    }
    let Some(val) = select_root_extremum(kind, &var, &sub_sol.answer, center.as_ref(), &filters)
    else {
        return Ok(None);
    };
    let sub = SubProof {
        role: SubProofRole::SystemEliminated,
        problem: eq,
        method: sub_sol.method,
        target_vars: sub_sol.target_vars,
        domain: sub_sol.domain,
        steps: sub_sol.steps,
        answer: sub_sol.answer,
        confidence: Confidence::Proved,
    };
    Ok(Some((eval_clean(&val), sub)))
}

fn select_root_extremum(
    kind: OptKind,
    var: &SymbolId,
    ans: &Answer,
    center: Option<&Expr>,
    filters: &[Expr],
) -> Option<Expr> {
    let filter_refs: Vec<&Expr> = filters.iter().collect();
    match (ans, center) {
        (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            None,
        ) => pick_finite_root(kind, var, roots, &filter_refs),
        (
            Answer::PeriodicSet {
                var: pv,
                families,
                completeness: Completeness::Complete,
            },
            None,
        ) if pv == var && kind.is_min() && is_gt_zero(filters, var) => {
            pick_smallest_pos_family(families)
        }
        (
            Answer::PeriodicSet {
                var: pv,
                families,
                completeness: Completeness::Complete,
            },
            Some(c),
        ) if pv == var && kind == OptKind::ArgMin && filters.is_empty() => {
            pick_closest_family(families, c)
        }
        _ => None,
    }
}

fn is_gt_zero(filters: &[Expr], var: &SymbolId) -> bool {
    matches!(filters, [Expr::Rel(RelOp::Gt, l, r)] if **l == Expr::Symbol(var.clone()) && **r == Expr::int(0))
}

fn pick_finite_root(
    kind: OptKind,
    var: &SymbolId,
    roots: &[crate::ast::Root],
    filters: &[&Expr],
) -> Option<Expr> {
    let mut best: Option<&Expr> = None;
    for r in roots {
        if !trig_v43_interval_verify::all_rels_hold(filters, var, &r.expr)? {
            continue;
        }
        best = Some(match best {
            None => &r.expr,
            Some(prev) => {
                let ord = trig_v43_interval_verify::cmp_const_real(&r.expr, prev)?;
                if (kind.is_min() && ord == Ordering::Less)
                    || (!kind.is_min() && ord == Ordering::Greater)
                {
                    &r.expr
                } else {
                    prev
                }
            }
        });
    }
    best.cloned()
}

fn pick_smallest_pos_family(families: &[PeriodicFamily]) -> Option<Expr> {
    let mut best: Option<Expr> = None;
    let zero = Expr::int(0);
    for f in families {
        let (k, _) =
            trig_v43_interval_verify::point_shifts(&f.base, &f.period, &zero, false, &zero)?;
        let cand = eval_clean(&trig_v43_interval_verify::shift_raw(&f.base, &f.period, k));
        best = Some(match best {
            None => cand,
            Some(prev) => {
                if trig_v43_interval_verify::cmp_const_real(&cand, &prev)? == Ordering::Less {
                    cand
                } else {
                    prev
                }
            }
        });
    }
    best
}

fn pick_closest_family(families: &[PeriodicFamily], center: &Expr) -> Option<Expr> {
    let mut best: Option<(Expr, Expr)> = None;
    for f in families {
        let (right, left) =
            trig_v43_interval_verify::point_shifts(&f.base, &f.period, center, true, center)?;
        for k in left..=right {
            let pt = eval_clean(&trig_v43_interval_verify::shift_raw(&f.base, &f.period, k));
            let d = Expr::func(
                FuncKind::Abs,
                vec![Expr::add(vec![
                    pt.clone(),
                    Expr::mul(vec![Expr::int(-1), center.clone()]),
                ])],
            );
            best = Some(match best {
                None => (pt, d),
                Some((bp, bd)) => match trig_v43_interval_verify::cmp_const_real(&d, &bd)? {
                    Ordering::Less => (pt, d),
                    Ordering::Greater => (bp, bd),
                    Ordering::Equal if trig_v43_interval_verify::const_eq(&pt, &bp) => (bp, bd),
                    Ordering::Equal => return None,
                },
            });
        }
    }
    best.map(|(p, _)| p)
}
