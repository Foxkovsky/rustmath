//! Exact univariate higher-root equation fallback routes:
//! 1. Complementary fourth-root sums: `root(4, A(x)) +/- root(4, B(x)) = c` (`A + B = S`).
//! 2. Cube-root sums: `c1*root(3, A) + c2*root(3, B) = c` or `= c3*root(3, C)`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Completeness, Domain, Expr, FuncKind, Obligation, Opts, RelOp, Report, Root,
    Solution, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;
use crate::verify::verify;

use super::alg_eq::real_roots;
use super::alg_eq_v43::build_eq_solution;
use super::ineq_extra::sorted_roots;
use super::radical_eq::expression_guards;
use super::radical_eq_ext::flatten_mul;

/// Attempts exact fourth-root and cube-root univariate equation fallback routes.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Expr::Rel(RelOp::Eq, left, right) = input else {
        return Ok(None);
    };
    let syms = input.free_symbols();
    let Some(var) = (!opts.allow_complex() && syms.len() == 1)
        .then(|| syms.into_iter().next())
        .flatten()
    else {
        return Ok(None);
    };
    if opts.target_var().is_some_and(|t| t != &var) {
        return Ok(None);
    }
    let cand = try_fourth_root_sum(input, left, right, &var)?
        .or(try_cube_root_sum(input, left, right, &var)?);
    let Some(solution) = cand else {
        return Ok(None);
    };
    let report = verify(&solution);
    Ok(report.passed().then_some((solution, report)))
}

fn finish_roots(
    input: &Expr,
    var: &SymbolId,
    raw: Vec<QuadSurd>,
    degree: u8,
) -> Result<Option<Solution>, Unsupported> {
    let sorted = sorted_roots(raw)?;
    let mut domain = Domain::real();
    expression_guards(input, var)
        .into_iter()
        .for_each(|g| domain.insert(g));
    let (answer, obligation) = if sorted.is_empty() {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        let mut roots = Vec::with_capacity(sorted.len());
        for pt in sorted {
            roots.push(Root {
                expr: canon(&pt.to_expr())?,
                multiplicity: 1,
            });
        }
        (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            Obligation::RootIsolation {
                degree: degree.clamp(1, 6),
            },
        )
    };
    Ok(Some(build_eq_solution(
        input, var, answer, obligation, domain, None,
    )))
}

fn poly_surd_roots(poly: &UniPoly) -> Result<Option<Vec<QuadSurd>>, Unsupported> {
    if poly.is_zero() {
        return Ok(None);
    }
    let ext = real_roots(poly)?;
    if ext.unresolved_real {
        return Ok(None);
    }
    let mut out = Vec::with_capacity(ext.roots.len());
    for (expr, _) in ext.roots {
        let Some(pt) = QuadSurd::try_from_expr(&expr)? else {
            return Ok(None);
        };
        out.push(pt);
    }
    Ok(Some(out))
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
            if let Some(r) = as_rat(x) {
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

fn nth_root_node(expr: &Expr, deg: i64) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if deg == 2 && a.len() == 1 => Some(a[0].clone()),
        Expr::Func(FuncKind::Root, a)
            if a.len() == 2 && matches!(&a[0], Expr::Int(v) if v.to_i64() == Some(deg)) =>
        {
            Some(a[1].clone())
        }
        Expr::Pow(b, e)
            if as_rat(e).is_some_and(|r| r.numer().is_one() && r.denom().to_i64() == Some(deg)) =>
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
        if let Some(r) = as_rat(f) {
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

fn parse_fourth_root_sum(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(UniPoly, UniPoly, i64, Rat, Rat)> {
    let (mut roots, mut c_sum) = (Vec::new(), Rat::zero());
    for (sc, term) in collect_diff_terms(left, right)? {
        if let Some((c, rad)) = scaled_var_root(&term, var, 4) {
            roots.push((sc.checked_mul(&c).ok()?, rad));
        } else if term.free_symbols().is_empty() {
            c_sum = c_sum
                .checked_add(&sc.checked_mul(&as_rat(&canon(&term).ok()?)?).ok()?)
                .ok()?;
        } else {
            return None;
        }
    }
    if roots.len() != 2 {
        return None;
    }
    let ((c2, b_e), (c1, a_e)) = (roots.pop()?, roots.pop()?);
    let sign = if c1 == c2 {
        1
    } else if c1 == c2.neg_val() {
        -1
    } else {
        return None;
    };
    let c = c_sum.neg_val().checked_div(&c1).ok()?;
    let (pa, pb) = (
        UniPoly::from_expr(&a_e, var).ok()??,
        UniPoly::from_expr(&b_e, var).ok()??,
    );
    if pa.degree().is_none_or(|d| d == 0 || d > 2) || pb.degree().is_none_or(|d| d == 0 || d > 2) {
        return None;
    }
    let sum_ab = pa.checked_add(&pb).ok()?;
    sum_ab
        .degree()
        .is_none_or(|d| d == 0)
        .then(|| (pa, pb, sign, c, sum_ab.coeff(0)))
}

fn fourth_y_roots(sign: i64, c: &Rat, s_const: &Rat) -> Result<Option<Vec<Rat>>, Unsupported> {
    let Ok(c2) = c.checked_mul(c) else {
        return Ok(None);
    };
    let Ok(const_y) = c2.checked_mul(&c2).and_then(|c4| c4.checked_sub(s_const)) else {
        return Ok(None);
    };
    let Ok(lin_y) = Rat::from_i64(-4 * sign).checked_mul(&c2) else {
        return Ok(None);
    };
    let Some(ys) = poly_surd_roots(&UniPoly::from_coeffs(vec![
        const_y,
        lin_y,
        Rat::from_i64(2),
    ])?)?
    else {
        return Ok(None);
    };
    let Ok(max_y) = c2.checked_div(&Rat::from_i64(4)) else {
        return Ok(None);
    };
    let (max_s, mut out) = (QuadSurd::from_rat(&max_y), Vec::new());
    for y in ys {
        if y.sign_real()? == Ordering::Less
            || (sign == 1 && y.cmp_real(&max_s)? == Ordering::Greater)
        {
            continue;
        }
        if !y.b().is_zero() {
            return Ok(None);
        }
        out.push(y.a().clone());
    }
    Ok(Some(out))
}

fn try_fourth_root_sum(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Solution>, Unsupported> {
    let Some((pa, pb, sign, c, s_const)) = parse_fourth_root_sum(left, right, var) else {
        return Ok(None);
    };
    if s_const.is_negative() || (sign == 1 && c.is_negative()) {
        return finish_roots(input, var, Vec::new(), 2);
    }
    let Some(ys) = fourth_y_roots(sign, &c, &s_const)? else {
        return Ok(None);
    };
    let (prod, mut kept) = (pa.checked_mul(&pb)?, Vec::new());
    for y in ys {
        let Ok(y4) = y.checked_pow(4) else {
            return Ok(None);
        };
        let Some(xs) = poly_surd_roots(&prod.checked_sub(&UniPoly::constant(y4))?)? else {
            return Ok(None);
        };
        for pt in xs {
            let (va, vb) = (pa.eval_surd(&pt)?, pb.eval_surd(&pt)?);
            if va.sign_real()? == Ordering::Less || vb.sign_real()? == Ordering::Less {
                continue;
            }
            if sign == -1 && va.checked_sub(&vb)?.sign_real()? != c.cmp(&Rat::zero()) {
                continue;
            }
            kept.push(pt);
        }
    }
    finish_roots(input, var, kept, 2)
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

fn try_cube_root_sum(
    input: &Expr,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<Solution>, Unsupported> {
    let Some((u, v, w)) = parse_cube_root_sum(left, right, var) else {
        return Ok(None);
    };
    let sum = u.checked_add(&v)?.checked_add(&w)?;
    let cands = if sum.is_zero() {
        if u.is_zero() || v.is_zero() || w.is_zero() {
            return Ok(None);
        }
        let (Some(a), Some(b), Some(c)) = (
            poly_surd_roots(&u)?,
            poly_surd_roots(&v)?,
            poly_surd_roots(&w)?,
        ) else {
            return Ok(None);
        };
        [a, b, c].concat()
    } else if w.is_zero() {
        let Some(rs) = poly_surd_roots(&sum)? else {
            return Ok(None);
        };
        rs
    } else {
        let cube = sum.checked_mul(&sum)?.checked_mul(&sum)?;
        let prod = u
            .checked_mul(&v)?
            .checked_mul(&w)?
            .checked_scale(&Rat::from_i64(27))?;
        let conseq = cube.checked_sub(&prod)?;
        if conseq.is_zero() || conseq.degree().is_some_and(|d| d > 6) {
            return Ok(None);
        }
        let Some(rs) = poly_surd_roots(&conseq)? else {
            return Ok(None);
        };
        rs
    };
    let (k27, mut kept) = (QuadSurd::from_rat(&Rat::from_i64(27)), Vec::new());
    for pt in cands {
        let (vu, vv, vw) = (u.eval_surd(&pt)?, v.eval_surd(&pt)?, w.eval_surd(&pt)?);
        let lhs = vu.checked_add(&vv)?.checked_add(&vw)?.checked_pow(3)?;
        let rhs = k27.checked_mul(&vu)?.checked_mul(&vv)?.checked_mul(&vw)?;
        if lhs == rhs && ((vu.is_zero() && vv.is_zero() && vw.is_zero()) || !(vu == vv && vv == vw))
        {
            kept.push(pt);
        }
    }
    finish_roots(input, var, kept, 3)
}
