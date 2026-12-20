//! Branch-tree merging and root-collision splitting for parametric higher-degree equations.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Condition, Expr, Guard, Obligation, RelOp, Root, Unsupported,
};
use crate::canon::canon;
use crate::poly::multivar::MultiPoly;

use super::parametric::{linear_branches, quadratic_branches};
use super::parametric_guards::perfect_square_poly;
use super::parametric_helpers::Branch;
use super::parametric_higher_cond::{
    QuadSurdParts, condition_feasible, extend_cond, univar_quad_linear_factors,
};

/// One polynomial factor of degree 1 or 2 in the target variable.
pub(super) enum FactorSpec {
    Linear(MultiPoly, MultiPoly),
    Quad(MultiPoly, MultiPoly, MultiPoly),
}

/// Builds a verified decision-tree branch list for a product of linear/quadratic factors.
pub(super) fn solve_factors(
    factors: &[FactorSpec],
    _total_degree: u32,
) -> Result<Option<Vec<Branch>>, Unsupported> {
    let mut active = vec![(
        Branch {
            condition: Condition::empty(),
            answer: Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            obligation: Obligation::NoSolutionProof,
        },
        0_u8,
    )];
    for factor in factors {
        let mut next_active = Vec::new();
        for (cur, cur_deg) in active {
            let base: Vec<Guard> = cur.condition.guards().iter().cloned().collect();
            let f_branches = factor_branches_under(factor, &base)?;
            for fb in f_branches {
                let d_fb = factor_branch_degree(factor, &fb);
                let next_deg = cur_deg.saturating_add(d_fb);
                if let Some(merged) = merge_branch(&cur, &fb, next_deg)? {
                    next_active.push((merged, next_deg));
                }
            }
            if next_active.len() > crate::ast::MAX_CONDITIONAL_BRANCHES {
                return Ok(None);
            }
        }
        active = next_active;
    }
    let mut final_branches = Vec::new();
    for (b, deg_u8) in active {
        let Some(split) = split_root_collisions(b, deg_u8, 0)? else {
            return Ok(None);
        };
        final_branches.extend(split);
        if final_branches.len() > crate::ast::MAX_CONDITIONAL_BRANCHES {
            return Ok(None);
        }
    }
    Ok(Some(final_branches))
}

fn factor_branch_degree(factor: &FactorSpec, fb: &Branch) -> u8 {
    if let Obligation::RootIsolation { degree } = fb.obligation {
        return degree;
    }
    let zero_in_cond = |poly: &MultiPoly| -> bool {
        if poly.is_zero() {
            return true;
        }
        fb.condition.guards().iter().any(|g| {
            g.op() == RelOp::Eq
                && MultiPoly::from_expr(g.lhs())
                    .ok()
                    .flatten()
                    .is_some_and(|p| p == *poly || p.checked_neg().ok() == Some(poly.clone()))
        })
    };
    match factor {
        FactorSpec::Linear(a, _) => u8::from(!zero_in_cond(a)),
        FactorSpec::Quad(a, b, _) => {
            if !zero_in_cond(a) {
                2
            } else {
                u8::from(!zero_in_cond(b))
            }
        }
    }
}

fn factor_branches_under(factor: &FactorSpec, base: &[Guard]) -> Result<Vec<Branch>, Unsupported> {
    let raw = match factor {
        FactorSpec::Linear(a, b) => linear_branches(a, b, base)?,
        FactorSpec::Quad(a, b, c) => quadratic_branches(a, b, c, base)?,
    };
    let mut feasible = Vec::new();
    for b in raw {
        if condition_feasible(&b.condition) {
            feasible.push(b);
        }
    }
    if feasible.len() == 1 {
        let mut only = feasible.remove(0);
        only.condition = Condition::from_guards(base.iter().cloned());
        return Ok(vec![only]);
    }
    Ok(feasible)
}

fn merge_branch(a: &Branch, b: &Branch, deg: u8) -> Result<Option<Branch>, Unsupported> {
    if !condition_feasible(&b.condition) {
        return Ok(None);
    }
    let answer = match (&a.answer, &b.answer) {
        (Answer::Identity(d), _) | (_, Answer::Identity(d)) => {
            return Ok(Some(Branch {
                condition: b.condition.clone(),
                answer: Answer::Identity(d.clone()),
                obligation: Obligation::IdentityProof,
            }));
        }
        (Answer::NoSolution { .. }, Answer::NoSolution { .. }) => {
            return Ok(Some(Branch {
                condition: b.condition.clone(),
                answer: Answer::NoSolution {
                    base_set: BaseSet::Real,
                },
                obligation: Obligation::NoSolutionProof,
            }));
        }
        (Answer::NoSolution { .. }, Answer::RootSet { roots, .. })
        | (Answer::RootSet { roots, .. }, Answer::NoSolution { .. }) => Answer::RootSet {
            roots: roots.clone(),
            completeness: Completeness::Complete,
        },
        (Answer::RootSet { roots: r1, .. }, Answer::RootSet { roots: r2, .. }) => {
            let mut merged = r1.clone();
            merged.extend(r2.iter().cloned());
            Answer::RootSet {
                roots: merged,
                completeness: Completeness::Complete,
            }
        }
        _ => return Ok(None),
    };
    Ok(Some(Branch {
        condition: b.condition.clone(),
        answer,
        obligation: Obligation::RootIsolation { degree: deg },
    }))
}

fn split_root_collisions(
    mut branch: Branch,
    deg: u8,
    depth: usize,
) -> Result<Option<Vec<Branch>>, Unsupported> {
    if depth > 8 {
        return Ok(None);
    }
    let Answer::RootSet { ref roots, .. } = branch.answer else {
        return Ok(Some(vec![branch]));
    };
    if let Some(res) = try_split_rat_vs_surd_pair(&branch, roots, deg, depth)? {
        return Ok(res);
    }
    for i in 0..roots.len() {
        for j in (i + 1)..roots.len() {
            match collision_poly(&roots[i].expr, &roots[j].expr)? {
                Collision::AlwaysDistinct => continue,
                Collision::AlwaysEqual => {
                    merge_root_pair(&mut branch, i, j)?;
                    return split_root_collisions(branch, deg, depth + 1);
                }
                Collision::Unsupported => return Ok(None),
                Collision::OnZero(poly) => {
                    if let Some(res) = split_pair_on_poly(&branch, i, j, poly, deg, depth)? {
                        return Ok(res);
                    }
                }
            }
        }
    }
    Ok(Some(vec![branch]))
}

fn split_pair_on_poly(
    branch: &Branch,
    i: usize,
    j: usize,
    poly: MultiPoly,
    deg: u8,
    depth: usize,
) -> Result<Option<Option<Vec<Branch>>>, Unsupported> {
    let p = perfect_square_poly(&poly).map(|(q, _)| q).unwrap_or(poly);
    let factors = match univar_quad_linear_factors(&p) {
        Some(v) if v.is_empty() => return Ok(None),
        Some(v) => v,
        None => vec![p],
    };
    for fac in factors {
        let eq = crate::canon::interval::canonical_guard(RelOp::Eq, fac.to_expr(), Expr::int(0))?;
        let neq = crate::canon::interval::canonical_guard(RelOp::Neq, fac.to_expr(), Expr::int(0))?;
        let eq_cond = extend_cond(&branch.condition, eq);
        let neq_cond = extend_cond(&branch.condition, neq);
        let (eq_ok, neq_ok) = (condition_feasible(&eq_cond), condition_feasible(&neq_cond));
        if !eq_ok && !neq_ok {
            return Ok(Some(Some(Vec::new())));
        }
        if !eq_ok {
            continue;
        }
        if !neq_ok {
            let mut merged = branch.clone();
            merge_root_pair(&mut merged, i, j)?;
            return Ok(Some(split_root_collisions(merged, deg, depth + 1)?));
        }
        let mut eq_b = branch.clone();
        eq_b.condition = eq_cond;
        merge_root_pair(&mut eq_b, i, j)?;
        let mut neq_b = branch.clone();
        neq_b.condition = neq_cond;
        let Some(mut out) = split_root_collisions(neq_b, deg, depth + 1)? else {
            return Ok(Some(None));
        };
        let Some(eq_out) = split_root_collisions(eq_b, deg, depth + 1)? else {
            return Ok(Some(None));
        };
        out.extend(eq_out);
        let capped = (out.len() <= crate::ast::MAX_CONDITIONAL_BRANCHES).then_some(out);
        return Ok(Some(capped));
    }
    Ok(None)
}

/// Handles collision between a rational root `r` and a conjugate quadratic-surd pair
/// `(A ± B*sqrt(D))/C`: on `norm = (A*Q - C*P)^2 - (B*Q)^2*D == 0`, Vieta collapses the pair
/// to `{r, 2*A/C - r}` with no square roots left.
fn try_split_rat_vs_surd_pair(
    branch: &Branch,
    roots: &[Root],
    deg: u8,
    depth: usize,
) -> Result<Option<Option<Vec<Branch>>>, Unsupported> {
    let parsed: Vec<Option<QuadSurdParts>> = roots
        .iter()
        .map(|r| QuadSurdParts::parse(&r.expr))
        .collect::<Result<Vec<_>, _>>()?;
    for (s1, p1_opt) in parsed.iter().enumerate() {
        let Some(p1) = p1_opt else {
            continue;
        };
        let Some(s2) = ((s1 + 1)..roots.len()).find(|&k| {
            roots[k].multiplicity == roots[s1].multiplicity
                && parsed[k]
                    .as_ref()
                    .is_some_and(|p2| p1.is_conjugate_of(p2).unwrap_or(false))
        }) else {
            continue;
        };
        for (r_idx, r) in roots.iter().enumerate() {
            if r_idx == s1 || r_idx == s2 || parsed[r_idx].is_some() {
                continue;
            }
            if let Some(res) =
                split_rat_surd_candidate(branch, p1, &r.expr, r_idx, s1, s2, deg, depth)?
            {
                return Ok(Some(res));
            }
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn split_rat_surd_candidate(
    branch: &Branch,
    p1: &QuadSurdParts,
    r_expr: &Expr,
    r_idx: usize,
    s1: usize,
    s2: usize,
    deg: u8,
    depth: usize,
) -> Result<Option<Option<Vec<Branch>>>, Unsupported> {
    let Some((p_num, q_den)) = super::multivar_rat::extract_fraction(r_expr)? else {
        return Ok(None);
    };
    let diff_rat =
        p1.a.checked_mul(&q_den)?
            .checked_sub(&p1.den.checked_mul(&p_num)?)?;
    let bq = p1.b.checked_mul(&q_den)?;
    let norm = diff_rat
        .checked_mul(&diff_rat)?
        .checked_sub(&bq.checked_mul(&bq)?.checked_mul(&p1.d)?)?;
    if norm.as_constant().is_some_and(|c| !c.is_zero()) {
        return Ok(None);
    }
    let guard_poly = perfect_square_poly(&norm).map(|(q, _)| q).unwrap_or(norm);
    if matches!(univar_quad_linear_factors(&guard_poly), Some(v) if v.is_empty()) {
        return Ok(None);
    }
    let eq =
        crate::canon::interval::canonical_guard(RelOp::Eq, guard_poly.to_expr(), Expr::int(0))?;
    let neq =
        crate::canon::interval::canonical_guard(RelOp::Neq, guard_poly.to_expr(), Expr::int(0))?;
    let (eq_cond, neq_cond) = (
        extend_cond(&branch.condition, eq),
        extend_cond(&branch.condition, neq),
    );
    let (eq_ok, neq_ok) = (condition_feasible(&eq_cond), condition_feasible(&neq_cond));
    if !eq_ok && !neq_ok {
        return Ok(Some(Some(Vec::new())));
    }
    if !eq_ok {
        return Ok(None);
    }
    let partner = vieta_partner(p1, r_expr)?;
    let mut eq_b = branch.clone();
    eq_b.condition = eq_cond;
    collapse_surd_pair_to_vieta(&mut eq_b, r_idx, s1, s2, partner)?;
    if !neq_ok {
        return Ok(Some(split_root_collisions(eq_b, deg, depth + 1)?));
    }
    let mut neq_b = branch.clone();
    neq_b.condition = neq_cond;
    let Some(mut out) = split_root_collisions(neq_b, deg, depth + 1)? else {
        return Ok(Some(None));
    };
    let Some(eq_out) = split_root_collisions(eq_b, deg, depth + 1)? else {
        return Ok(Some(None));
    };
    out.extend(eq_out);
    Ok(Some(
        (out.len() <= crate::ast::MAX_CONDITIONAL_BRANCHES).then_some(out),
    ))
}

fn vieta_partner(surd: &QuadSurdParts, r_expr: &Expr) -> Result<Expr, Unsupported> {
    let two_a = surd.a.checked_scale(&crate::num::Rat::from_i64(2))?;
    let sum = super::parametric::poly_ratio(&two_a, &surd.den)?;
    canon(&Expr::add(vec![
        sum,
        Expr::mul(vec![Expr::int(-1), r_expr.clone()]),
    ]))
}

fn collapse_surd_pair_to_vieta(
    branch: &mut Branch,
    r_idx: usize,
    s1: usize,
    s2: usize,
    partner: Expr,
) -> Result<(), Unsupported> {
    let Answer::RootSet { ref mut roots, .. } = branch.answer else {
        return Ok(());
    };
    let m_s = roots[s1].multiplicity;
    let r_expr = roots[r_idx].expr.clone();
    roots[r_idx].multiplicity = roots[r_idx].multiplicity.saturating_add(m_s);
    // Remove s2 first (s2 > s1) so indices remain valid.
    roots.remove(s2);
    roots.remove(s1);
    if canon(&partner)? == canon(&r_expr)? {
        if let Some(existing) = roots.iter_mut().find(|rt| rt.expr == r_expr) {
            existing.multiplicity = existing.multiplicity.saturating_add(m_s);
        }
    } else {
        roots.push(Root {
            expr: partner,
            multiplicity: m_s,
        });
    }
    Ok(())
}

enum Collision {
    AlwaysDistinct,
    AlwaysEqual,
    OnZero(MultiPoly),
    Unsupported,
}

fn collision_poly(a: &Expr, b: &Expr) -> Result<Collision, Unsupported> {
    if canon(a)? == canon(b)? {
        return Ok(Collision::AlwaysEqual);
    }
    let diff = Expr::add(vec![a.clone(), Expr::mul(vec![Expr::int(-1), b.clone()])]);
    if let Some((num, _den)) = super::multivar_rat::extract_fraction(&diff)? {
        if num.is_zero() {
            return Ok(Collision::AlwaysEqual);
        }
        if num.as_constant().is_some() {
            return Ok(Collision::AlwaysDistinct);
        }
        return Ok(Collision::OnZero(num));
    }
    if let (Some(sa), Some(sb)) = (QuadSurdParts::parse(a)?, QuadSurdParts::parse(b)?)
        && sa.is_conjugate_of(&sb)?
    {
        return Ok(Collision::AlwaysDistinct);
    }
    if let (Some((s1, r1)), Some((s2, r2))) = (signed_sqrt_poly(a), signed_sqrt_poly(b)) {
        if s1 != s2 {
            return Ok(Collision::AlwaysDistinct);
        }
        let d = r1.checked_sub(&r2)?;
        if d.is_zero() {
            return Ok(Collision::AlwaysEqual);
        }
        return Ok(if d.as_constant().is_some() {
            Collision::AlwaysDistinct
        } else {
            Collision::OnZero(d)
        });
    }
    // Rational vs quadratic surd is already handled at the pair level by
    // `try_split_rat_vs_surd_pair`; if it survived past that loop, norm != 0 is already guaranteed.
    if (QuadSurdParts::parse(a)?.is_some() && super::multivar_rat::extract_fraction(b)?.is_some())
        || (QuadSurdParts::parse(b)?.is_some()
            && super::multivar_rat::extract_fraction(a)?.is_some())
    {
        return Ok(Collision::AlwaysDistinct);
    }
    Ok(Collision::Unsupported)
}

fn signed_sqrt_poly(expr: &Expr) -> Option<(i8, MultiPoly)> {
    match expr {
        Expr::Func(crate::ast::FuncKind::Sqrt, args) if args.len() == 1 => {
            Some((1, MultiPoly::from_expr(&args[0]).ok()??))
        }
        Expr::Mul(items) if items.len() == 2 && items[0] == Expr::int(-1) => {
            let (s, p) = signed_sqrt_poly(&items[1])?;
            Some((-s, p))
        }
        _ => None,
    }
}

fn merge_root_pair(branch: &mut Branch, i: usize, j: usize) -> Result<(), Unsupported> {
    let Answer::RootSet { ref mut roots, .. } = branch.answer else {
        return Ok(());
    };
    let rj = roots.remove(j);
    let ri = &mut roots[i];
    if rj.expr.free_symbols().len() < ri.expr.free_symbols().len() {
        ri.expr = rj.expr;
    }
    ri.multiplicity = ri.multiplicity.saturating_add(rj.multiplicity);
    Ok(())
}
