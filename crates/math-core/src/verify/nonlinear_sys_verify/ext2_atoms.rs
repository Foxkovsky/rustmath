//! Verify finite monomial and radical substitutions of two-variable systems.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, Step, StepDetail, SubProofRole,
    SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::verify::{domain_check, eval, exact_eval};

use super::ext2::{
    Tuple, eq_equiv, verify_answer_exact, verify_answer_soundness, verify_back_sub_gate,
};
use super::{VerificationContext, satisfies, substitute, tuples_equivalent};

pub(super) fn check_two_atom(
    ctx: &VerificationContext<'_>,
    step: &Step,
    rows: &[Expr],
    uv_rows: &[Expr],
    vars: &[SymbolId; 2],
) -> Option<()> {
    let u = SymbolId::new("u_s");
    let v = SymbolId::new("v_s");
    if uv_rows.len() != 2 || vars.contains(&u) || vars.contains(&v) {
        return None;
    }
    let uv = [u.clone(), v.clone()];
    let map = infer_matching_map(rows, uv_rows, vars, &uv)?;
    if matches!(map, MapKind::Powers(_)) {
        if !domain_check::intrinsic_only(ctx.active_domain, ctx.original_problem) {
            return None;
        }
        domain_check::check_domain(ctx.active_domain, ctx.original_problem, &step.after).ok()?;
    }
    match step.rule.as_str() {
        "kernel_eliminate_variable" => {
            if !crate::verify::is_no_op(&step.before, ctx.original_problem) || !step.args.is_empty()
            {
                return None;
            }
            verify_answer_soundness(ctx, vars)
        }
        "system_nonlinear_solve_reduced" => {
            let Some(StepDetail::SubProof(proof)) = &step.detail else {
                return None;
            };
            if step.before != step.after
                || step.args != [Expr::Symbol(u.clone())]
                || proof.problem != step.after
                || proof.role != SubProofRole::SystemEliminated
                || proof.confidence != Confidence::Proved
            {
                return None;
            }
            let uv_tuples = extract_uv_pairs(&proof.answer, &u, &v)?;
            if let MapKind::Powers([x, y]) = map {
                if proof.target_vars != uv
                    || !domain_check::intrinsic_only(&proof.domain, &proof.problem)
                {
                    return None;
                }
                // The checked reduced rows and the original domain give
                // disjoint fibers. Count them, then verify every actual
                // tuple and its distinctness on the original input.
                let mut count = 0usize;
                for (i, (a, b)) in uv_tuples.iter().enumerate() {
                    if uv_tuples[..i].contains(&(a.clone(), b.clone())) {
                        return None;
                    }
                    count = count.checked_add(x.weight(a)? * y.weight(b)?)?;
                }
                verify_answer_soundness(ctx, vars)?;
                return super::substitution::check_count(ctx, count);
            }
            let expected = invert_uv_pairs(&uv_tuples, vars, &map, rows)?;
            verify_answer_exact(ctx, vars, &expected)
        }
        "system_nonlinear_back_sub" => verify_back_sub_gate(ctx, step, vars),
        _ => None,
    }
}

#[derive(Clone)]
enum MapKind {
    Powers([Axis; 2]),
    Radicals {
        k1: u32,
        l1: Expr,
        k2: u32,
        l2: Expr,
    },
}

fn infer_matching_map(
    rows: &[Expr],
    reduced: &[Expr],
    vars: &[SymbolId; 2],
    uv: &[SymbolId; 2],
) -> Option<MapKind> {
    if let Some(axes) = power_map(rows, reduced, vars, uv) {
        return Some(MapKind::Powers(axes));
    }
    let map = collect_two_radicals(rows, vars)?;
    let MapKind::Radicals { k1, l1, k2, l2 } = &map else {
        return None;
    };
    let bind = BTreeMap::from([
        (uv[0].clone(), make_root(*k1, l1)),
        (uv[1].clone(), make_root(*k2, l2)),
    ]);
    rows.iter()
        .zip(reduced)
        .all(|(orig, target)| {
            let back = normalize_back(&substitute(target, &bind), &map);
            eq_equiv(&normalize_back(orig, &map), &back)
        })
        .then_some(map)
}

fn make_root(k: u32, rad: &Expr) -> Expr {
    if k == 2 {
        Expr::func(FuncKind::Sqrt, vec![rad.clone()])
    } else {
        Expr::func(FuncKind::Root, vec![Expr::int(i64::from(k)), rad.clone()])
    }
}

fn normalize_back(e: &Expr, map: &MapKind) -> Expr {
    match e {
        Expr::Pow(b, exp) => {
            let nb = normalize_back(b, map);
            let ne = normalize_back(exp, map);
            if let Some((deg, rad)) = as_root(&nb)
                && let Expr::Int(p) = &ne
                && let Some(pv) = p.to_i64()
                && pv > 0
            {
                let pv_u = u32::try_from(pv).unwrap_or(0);
                if pv_u == deg {
                    return rad;
                }
                if deg.is_multiple_of(pv_u) && pv_u > 0 {
                    return make_root(deg / pv_u, &rad);
                }
            }
            Expr::pow(nb, ne)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let arg = normalize_back(&args[0], map);
            if let MapKind::Radicals { k1, l1, k2, l2 } = map
                && k1.is_multiple_of(2)
                && k2.is_multiple_of(2)
                && eval::eval_diff_is_zero(&arg, &Expr::mul(vec![l1.clone(), l2.clone()]))
            {
                return Expr::mul(vec![
                    Expr::func(FuncKind::Sqrt, vec![l1.clone()]),
                    Expr::func(FuncKind::Sqrt, vec![l2.clone()]),
                ]);
            }
            Expr::func(FuncKind::Sqrt, vec![arg])
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| normalize_back(x, map)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| normalize_back(x, map)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, normalize_back(l, map), normalize_back(r, map)),
        other => other.clone(),
    }
}

fn collect_two_radicals(rows: &[Expr], vars: &[SymbolId; 2]) -> Option<MapKind> {
    let mut raw = Vec::new();
    for r in rows {
        walk_radicals(r, vars, &mut raw);
    }
    let mut grouped: Vec<(u32, Expr)> = Vec::new();
    for (deg, rad) in raw {
        if let Some(e) = grouped
            .iter_mut()
            .find(|(_, g)| eval::eval_diff_is_zero(g, &rad))
        {
            e.0 = e.0.max(deg);
        } else {
            grouped.push((deg, rad));
        }
    }
    if grouped.len() != 2 {
        return None;
    }
    let (a1, b1, _) = affine_rat(&grouped[0].1, vars)?;
    let (a2, b2, _) = affine_rat(&grouped[1].1, vars)?;
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    (!det.is_zero()).then(|| MapKind::Radicals {
        k1: grouped[0].0,
        l1: grouped[0].1.clone(),
        k2: grouped[1].0,
        l2: grouped[1].1.clone(),
    })
}

fn walk_radicals(e: &Expr, vars: &[SymbolId; 2], out: &mut Vec<(u32, Expr)>) {
    if let Some((k, r)) = as_root(e)
        && !r.free_symbols().is_empty()
        && affine_rat(&r, vars).is_some()
    {
        out.push((k, r));
    }
    let _ = e.any_child(|c| {
        walk_radicals(c, vars, out);
        false
    });
}

fn as_root(e: &Expr) -> Option<(u32, Expr)> {
    match e {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => Some((2, a[0].clone())),
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let k = u32::try_from(exact_eval::as_int(&a[0])?.to_i64()?).ok()?;
            (2..=6).contains(&k).then(|| (k, a[1].clone()))
        }
        _ => None,
    }
}

fn affine_rat(e: &Expr, vars: &[SymbolId; 2]) -> Option<(Rat, Rat, Rat)> {
    let p = MultiPoly::from_expr(e).ok()??;
    let (mut a, mut b, mut c) = (Rat::zero(), Rat::zero(), Rat::zero());
    for (m, coeff) in p.terms() {
        if m.is_empty() {
            c = c.checked_add(coeff).ok()?;
        } else if m.len() == 1 {
            let (s, d) = m.first_key_value()?;
            if *d != 1 {
                return None;
            }
            if s == &vars[0] {
                a = a.checked_add(coeff).ok()?;
            } else if s == &vars[1] {
                b = b.checked_add(coeff).ok()?;
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    Some((a, b, c))
}

fn extract_uv_pairs(ans: &Answer, u: &SymbolId, v: &SymbolId) -> Option<Vec<(QuadSurd, QuadSurd)>> {
    match ans {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => Some(Vec::new()),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } if free_vars.is_empty() => Some(vec![(
            exact_eval::constant_expr_value(assignments.get(u)?)?,
            exact_eval::constant_expr_value(assignments.get(v)?)?,
        )]),
        Answer::SolutionTuples {
            tuples,
            completeness: Completeness::Complete,
            ..
        } => tuples
            .iter()
            .map(|t| {
                Some((
                    exact_eval::constant_expr_value(t.get(u)?)?,
                    exact_eval::constant_expr_value(t.get(v)?)?,
                ))
            })
            .collect(),
        _ => None,
    }
}

fn invert_uv_pairs(
    pairs: &[(QuadSurd, QuadSurd)],
    vars: &[SymbolId; 2],
    map: &MapKind,
    rows: &[Expr],
) -> Option<Vec<Tuple>> {
    let mut out: Vec<Tuple> = Vec::new();
    for (uv, vv) in pairs {
        for (x, y) in invert_one(uv, vv, vars, map)? {
            let mut t = Tuple::new();
            t.insert(vars[0].clone(), x.to_expr());
            t.insert(vars[1].clone(), y.to_expr());
            if rows.iter().all(|r| satisfies(r, &t))
                && !out.iter().any(|p| tuples_equivalent(p, &t, vars))
            {
                out.push(t);
            }
        }
    }
    Some(out)
}

fn invert_one(
    uv: &QuadSurd,
    vv: &QuadSurd,
    vars: &[SymbolId; 2],
    map: &MapKind,
) -> Option<Vec<(QuadSurd, QuadSurd)>> {
    match map {
        MapKind::Powers(_) => None,
        MapKind::Radicals { k1, l1, k2, l2 } => {
            if (k1.is_multiple_of(2) && uv.sign_real().ok()?.is_lt())
                || (k2.is_multiple_of(2) && vv.sign_real().ok()?.is_lt())
            {
                return Some(Vec::new());
            }
            let (r1, r2) = (uv.checked_pow(*k1).ok()?, vv.checked_pow(*k2).ok()?);
            let (a1, b1, c1) = affine_rat(l1, vars)?;
            let (a2, b2, c2) = affine_rat(l2, vars)?;
            let d1 = r1.checked_sub(&QuadSurd::from_rat(&c1)).ok()?;
            let d2 = r2.checked_sub(&QuadSurd::from_rat(&c2)).ok()?;
            let det = QuadSurd::from_rat(
                &a1.checked_mul(&b2)
                    .ok()?
                    .checked_sub(&a2.checked_mul(&b1).ok()?)
                    .ok()?,
            );
            let xv = d1
                .checked_mul(&QuadSurd::from_rat(&b2))
                .ok()?
                .checked_sub(&d2.checked_mul(&QuadSurd::from_rat(&b1)).ok()?)
                .ok()?
                .checked_div(&det)
                .ok()?;
            let yv = QuadSurd::from_rat(&a1)
                .checked_mul(&d2)
                .ok()?
                .checked_sub(&QuadSurd::from_rat(&a2).checked_mul(&d1).ok()?)
                .ok()?
                .checked_div(&det)
                .ok()?;
            Some(vec![(xv, yv)])
        }
    }
}

/// A nonzero integer power has either one real antecedent, or two
/// opposite ones for a positive value and an even power. This count
/// depends only on parity and on whether the original axis excludes zero.
#[derive(Clone, Copy)]
struct Axis {
    power: u32,
    punctured: bool,
}

impl Axis {
    fn weight(self, x: &QuadSurd) -> Option<usize> {
        if x.is_zero() {
            return Some(usize::from(!self.punctured));
        }
        if self.power % 2 == 1 {
            return Some(1);
        }
        Some(if x.sign_real().ok()?.is_gt() { 2 } else { 0 })
    }

    fn minimum(self, p: &MultiPoly, v: &SymbolId) -> u32 {
        if !self.punctured {
            return 0;
        }
        p.terms()
            .keys()
            .map(|m| m.get(v).copied().unwrap_or(0))
            .min()
            .unwrap_or(0)
    }
}

/// Recover absolute powers from degree spans. A common monomial can
/// move between the two equations' representations only on axes whose
/// zero is already excluded. No search for divisors is needed.
fn power_map(
    rows: &[Expr],
    reduced: &[Expr],
    vars: &[SymbolId; 2],
    uv: &[SymbolId; 2],
) -> Option<[Axis; 2]> {
    if !rows
        .iter()
        .chain(reduced)
        .all(crate::poly::bivariate::bounded_row)
    {
        return None;
    }
    let src = super::resultant::Problem::read(rows)?;
    let target = super::resultant::Problem::read(reduced)?;
    if !target.poles.is_empty()
        || src.poles.iter().any(|d| d.terms().len() != 1)
        || reduced
            .iter()
            .any(|p| p.free_symbols().iter().any(|v| !uv.contains(v)))
    {
        return None;
    }
    let mut axes = [Axis {
        power: 0,
        punctured: false,
    }; 2];
    for i in 0..2 {
        let v = &vars[i];
        axes[i].punctured = src.poles.iter().any(|p| p.degree_in(v) > 0);
        let width = src
            .equations
            .iter()
            .map(|p| p.degree_in(v) - axes[i].minimum(p, v))
            .max()?;
        let degree = target.equations.iter().map(|p| p.degree_in(&uv[i])).max()?;
        axes[i].power = width.checked_div(degree)?;
        if axes[i].power == 0 {
            return None;
        }
    }
    (0u8..4).find_map(|mask| {
        let inverse = [0, 1].map(|i| mask & (1 << i) != 0);
        if (0..2).any(|i| inverse[i] && !axes[i].punctured) {
            return None;
        }
        for (f, g) in src.equations.iter().zip(&target.equations) {
            matches_power_row(f, g, vars, uv, axes, inverse)?;
        }
        Some(axes)
    })
}

/// Check every transformed coefficient against the original residual.
/// The exponent map is injective and both supports must have equal size.
fn matches_power_row(
    f: &MultiPoly,
    g: &MultiPoly,
    vars: &[SymbolId; 2],
    uv: &[SymbolId; 2],
    axes: [Axis; 2],
    inverse: [bool; 2],
) -> Option<()> {
    if f.terms().len() != g.terms().len() {
        return None;
    }
    let shift = [0, 1].map(|i| {
        if inverse[i] {
            f.degree_in(&vars[i])
        } else {
            axes[i].minimum(f, &vars[i])
        }
    });
    let mut scale = None;
    for (m, c) in g.terms() {
        let mut key = crate::poly::multivar::Monomial::new();
        for i in 0..2 {
            let t = m
                .get(&uv[i])
                .copied()
                .unwrap_or(0)
                .checked_mul(axes[i].power)?;
            let n = if inverse[i] {
                shift[i].checked_sub(t)?
            } else {
                shift[i].checked_add(t)?
            };
            if n > 0 {
                key.insert(vars[i].clone(), n);
            }
        }
        let a = f.terms().get(&key)?;
        if let Some(q) = &scale {
            if c.checked_mul(q).ok()? != *a {
                return None;
            }
        } else {
            scale = Some(a.checked_div(c).ok()?);
        }
    }
    Some(())
}
