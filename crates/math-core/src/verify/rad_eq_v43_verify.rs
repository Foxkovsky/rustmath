//! Independent TCB verifier for cube-root sum univariate equation fallback routes:
//! `c1*root(3, A) + c2*root(3, B) = c` or `= c3*root(3, C)`.
#![forbid(unsafe_code)]

use crate::ast::{Answer, BaseSet, Completeness, Expr, FuncKind, RelOp, Step, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::interval_scan::{roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::{exact_eval, sturm};

/// Verifies `RootIsolation` or `NoSolutionProof` steps produced by `rad_eq_v43`.
pub(crate) fn check(ctx: &VerificationContext<'_>, _step: &Step) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return false;
    };
    let syms = ctx.original_problem.free_symbols();
    let Some(var) = (ctx.active_domain.base_set == BaseSet::Real && syms.len() == 1)
        .then(|| syms.into_iter().next())
        .flatten()
    else {
        return false;
    };
    let hints = claimed_hints(ctx);
    expected_cube_root_sum(left, right, &var, &hints).is_some_and(|exp| match_expected(ctx, exp))
}

fn claimed_hints(ctx: &VerificationContext<'_>) -> Vec<QuadSurd> {
    let mut out = Vec::new();
    let Some(Answer::RootSet { roots, .. }) = ctx.answer else {
        return out;
    };
    for r in roots {
        if let Some(q) = exact_eval::constant_expr_value(&r.expr) {
            if !q.b().is_zero()
                && let Ok(conj) = QuadSurd::new(q.a().clone(), q.b().neg_val(), q.d().clone())
                && !out.contains(&conj)
            {
                out.push(conj);
            }
            if !out.contains(&q) {
                out.push(q);
            }
        }
    }
    out
}

fn hint_min_poly(h: &QuadSurd) -> Option<UniPoly> {
    if h.b().is_zero() {
        return UniPoly::from_coeffs(vec![h.a().neg_val(), Rat::one()]).ok();
    }
    let a2 = h.a().checked_mul(h.a()).ok()?;
    let b2d = h
        .b()
        .checked_mul(h.b())
        .ok()?
        .checked_mul(&Rat::from_int(h.d().clone()))
        .ok()?;
    let c1 = h.a().checked_mul(&Rat::from_i64(-2)).ok()?;
    UniPoly::from_coeffs(vec![a2.checked_sub(&b2d).ok()?, c1, Rat::one()]).ok()
}

fn certified_roots(poly: &UniPoly, hints: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    if poly.is_zero() {
        return None;
    }
    let count = sturm::real_root_count(poly).ok()?;
    if count == 0 {
        return Some(Vec::new());
    }
    if let Some(rs) = roots_of(poly)
        && rs.len() == count
    {
        return Some(rs);
    }
    let (mut rem, mut found) = (poly.clone(), Vec::new());
    for h in hints {
        if !rem.eval_surd(h).is_ok_and(|v| v.is_zero()) {
            continue;
        }
        found.push(h.clone());
        if !h.b().is_zero()
            && let Ok(conj) = QuadSurd::new(h.a().clone(), h.b().neg_val(), h.d().clone())
        {
            found.push(conj);
        }
        if let Some(mp) = hint_min_poly(h) {
            while rem.degree() >= mp.degree() {
                let Ok((q, r)) = rem.checked_div_rem(&mp) else {
                    break;
                };
                if !r.is_zero() {
                    break;
                }
                rem = q;
            }
        }
    }
    if let Some(rs) = roots_of(&rem) {
        found.extend(rs);
    }
    let unique = sorted_critical(found)?;
    (unique.len() == count).then_some(unique)
}

fn match_expected(ctx: &VerificationContext<'_>, expected: Vec<QuadSurd>) -> bool {
    let Some(expected) = sorted_critical(expected) else {
        return false;
    };
    match ctx.answer {
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => expected.is_empty(),
        Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }) if roots.len() == expected.len() && roots.iter().all(|r| r.multiplicity == 1) => roots
            .iter()
            .map(|r| exact_eval::constant_expr_value(&r.expr))
            .collect::<Option<Vec<_>>>()
            .and_then(sorted_critical)
            .is_some_and(|got| got == expected),
        _ => false,
    }
}

fn flatten_signed(e: &Expr, sc: &Rat, depth: usize, out: &mut Vec<(Rat, Expr)>) -> Option<()> {
    if depth > 32 {
        return None;
    }
    if let Expr::Add(xs) = e {
        return xs
            .iter()
            .try_for_each(|x| flatten_signed(x, sc, depth + 1, out));
    }
    if let Expr::Mul(xs) = e {
        let (mut k, mut ys_opt, mut ok) = (Rat::one(), None, true);
        for x in xs {
            if let Some(r) = exact_eval::constant_rational(x) {
                k = k.checked_mul(&r).ok()?;
            } else if let Expr::Add(ys) = x
                && ys_opt.is_none()
            {
                ys_opt = Some(ys.as_slice());
            } else {
                ok = false;
                break;
            }
        }
        if ok && let Some(ys) = ys_opt {
            let next = sc.checked_mul(&k).ok()?;
            return ys
                .iter()
                .try_for_each(|y| flatten_signed(y, &next, depth + 1, out));
        }
    }
    out.push((sc.clone(), e.clone()));
    Some(())
}

fn collect_diff_terms(left: &Expr, right: &Expr) -> Option<Vec<(Rat, Expr)>> {
    let mut out = Vec::new();
    flatten_signed(left, &Rat::one(), 0, &mut out)?;
    flatten_signed(right, &Rat::from_i64(-1), 0, &mut out)?;
    Some(out)
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        other => out.push(other),
    }
}

fn nth_root_node(expr: &Expr, deg: i64) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if deg == 2 && a.len() == 1 => Some(a[0].clone()),
        Expr::Func(FuncKind::Root, a)
            if a.len() == 2 && exact_eval::as_int(&a[0]).and_then(|v| v.to_i64()) == Some(deg) =>
        {
            Some(a[1].clone())
        }
        Expr::Pow(b, e)
            if exact_eval::constant_rational(e)
                .is_some_and(|r| r.numer().is_one() && r.denom().to_i64() == Some(deg)) =>
        {
            Some(b.as_ref().clone())
        }
        _ => None,
    }
}

fn scaled_var_root(expr: &Expr, var: &SymbolId, deg: i64) -> Option<(Rat, Expr)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let (mut coeff, mut rad) = (Rat::one(), None);
    for f in factors {
        if let Some(r) = exact_eval::constant_rational(f) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if rad.is_none()
            && let Some(r) = nth_root_node(f, deg)
            && r.free_symbols().contains(var)
        {
            rad = Some(r);
        } else {
            return None;
        }
    }
    (!coeff.is_zero()).then_some((coeff, rad?))
}

fn parse_cube_root_sum(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let (mut cbrts, mut rem) = (Vec::new(), UniPoly::zero());
    for (sc, term) in collect_diff_terms(left, right)? {
        if let Some((k, rad)) = scaled_var_root(&term, var, 3) {
            let p = UniPoly::from_expr(&rad, var).ok()??;
            cbrts.push(
                p.checked_scale(&sc.checked_mul(&k).ok()?.checked_pow(3).ok()?)
                    .ok()?,
            );
        } else {
            let p = UniPoly::from_expr(&term, var).ok()??;
            rem = rem.checked_add(&p.checked_scale(&sc).ok()?).ok()?;
        }
    }
    let (u, v, w) = match cbrts.len() {
        3 if rem.is_zero() => (cbrts.remove(0), cbrts.remove(0), cbrts.remove(0)),
        2 if rem.degree().is_none_or(|d| d == 0) => (
            cbrts.remove(0),
            cbrts.remove(0),
            UniPoly::constant(rem.coeff(0).checked_pow(3).ok()?),
        ),
        _ => return None,
    };
    [u.degree(), v.degree(), w.degree()]
        .into_iter()
        .all(|d| d.is_none_or(|n| n <= 2))
        .then_some((u, v, w))
}

fn cube_root_candidates(
    u: &UniPoly,
    v: &UniPoly,
    w: &UniPoly,
    hints: &[QuadSurd],
) -> Option<Vec<QuadSurd>> {
    let sum = u.checked_add(v).ok()?.checked_add(w).ok()?;
    if sum.is_zero() {
        if u.is_zero() || v.is_zero() || w.is_zero() {
            return None;
        }
        return Some(
            [
                certified_roots(u, hints)?,
                certified_roots(v, hints)?,
                certified_roots(w, hints)?,
            ]
            .concat(),
        );
    }
    if w.is_zero() {
        return certified_roots(&sum, hints);
    }
    let cube = sum.checked_mul(&sum).ok()?.checked_mul(&sum).ok()?;
    let prod = u
        .checked_mul(v)
        .ok()?
        .checked_mul(w)
        .ok()?
        .checked_scale(&Rat::from_i64(27))
        .ok()?;
    let conseq = cube.checked_sub(&prod).ok()?;
    if conseq.is_zero() || conseq.degree().is_some_and(|d| d > 6) {
        return None;
    }
    certified_roots(&conseq, hints)
}

fn expected_cube_root_sum(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    hints: &[QuadSurd],
) -> Option<Vec<QuadSurd>> {
    let (u, v, w) = parse_cube_root_sum(left, right, var)?;
    let cands = cube_root_candidates(&u, &v, &w, hints)?;
    let (k27, mut kept) = (QuadSurd::from_rat(&Rat::from_i64(27)), Vec::new());
    for pt in cands {
        let (vu, vv, vw) = (
            u.eval_surd(&pt).ok()?,
            v.eval_surd(&pt).ok()?,
            w.eval_surd(&pt).ok()?,
        );
        let lhs = vu
            .checked_add(&vv)
            .ok()?
            .checked_add(&vw)
            .ok()?
            .checked_pow(3)
            .ok()?;
        let rhs = k27
            .checked_mul(&vu)
            .ok()?
            .checked_mul(&vv)
            .ok()?
            .checked_mul(&vw)
            .ok()?;
        if lhs == rhs && ((vu.is_zero() && vv.is_zero() && vw.is_zero()) || !(vu == vv && vv == vw))
        {
            kept.push(pt);
        }
    }
    Some(kept)
}
