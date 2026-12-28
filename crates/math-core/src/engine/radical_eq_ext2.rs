//! Additional cube-root equation shapes: sqrt-vs-cbrt, three cube roots,
//! and monomial cube roots.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::alg_eq::difference;
use super::m2_radical_filter::eval_rat_surd;
use super::poly_extract::rat_expr;
use super::radical_eq_ext::{collect_diff_terms, flatten_mul, scaled_any_root, scaled_sqrt_flat};

/// Cube-root equation shapes reduced to a rational/polynomial consequence.
pub(super) enum ExtForm2 {
    SqrtEq { a: Expr, b: Expr, same_sign: bool },
    Three { u: Expr, v: Expr, w: Expr },
    Monomial { lhs_cube: Expr, rhs_cube: Expr },
}

/// Parses additional cube-root shapes from `left = right`.
pub(super) fn parse(left: &Expr, right: &Expr) -> Option<ExtForm2> {
    parse_sqrt_eq_cbrt(left, right)
        .or_else(|| parse_three_cbrt(left, right))
        .or_else(|| parse_monomial_cbrt(left, right))
}

/// Returns the polynomial/rational consequence `P(x)` for `ExtForm2`.
pub(super) fn target_polynomial(form: &ExtForm2) -> Result<Option<Expr>, Unsupported> {
    match form {
        ExtForm2::SqrtEq { a, b, .. } => Ok(Some(difference(
            &Expr::pow(a.clone(), Expr::int(3)),
            &Expr::pow(b.clone(), Expr::int(2)),
        ))),
        ExtForm2::Three { u, v, w } => {
            let sum = Expr::add(vec![u.clone(), v.clone(), w.clone()]);
            Ok(Some(difference(
                &Expr::pow(sum, Expr::int(3)),
                &Expr::mul(vec![Expr::int(27), u.clone(), v.clone(), w.clone()]),
            )))
        }
        ExtForm2::Monomial { lhs_cube, rhs_cube } => Ok(Some(difference(lhs_cube, rhs_cube))),
    }
}

/// Exact `QuadSurd` satisfaction check for `ExtForm2` candidates.
pub(super) fn satisfies_surd(
    form: &ExtForm2,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    match form {
        ExtForm2::SqrtEq { a, b, same_sign } => check_sqrt_eq_cbrt(a, b, *same_sign, var, point),
        ExtForm2::Three { u, v, w } => check_three_cbrt(u, v, w, var, point),
        ExtForm2::Monomial { lhs_cube, rhs_cube } => {
            let (Some(l), Some(r)) = (
                eval_rat_surd(lhs_cube, var, point)?,
                eval_rat_surd(rhs_cube, var, point)?,
            ) else {
                return Ok(false);
            };
            Ok(l == r)
        }
    }
}

fn parse_sqrt_eq_cbrt(left: &Expr, right: &Expr) -> Option<ExtForm2> {
    let terms = collect_diff_terms(left, right);
    if terms.len() != 2 {
        return None;
    }
    let (mut sq, mut cb) = (None, None);
    for t in terms {
        if let Some((c, r)) = scaled_sqrt_flat(&t) {
            if sq.is_some() {
                return None;
            }
            sq = Some((c, r));
        } else if let Some((c, 3, r)) = scaled_any_root(&t) {
            if cb.is_some() {
                return None;
            }
            cb = Some((c, r));
        } else {
            return None;
        }
    }
    let ((c1, r1), (c2, r2)) = (sq?, cb?);
    let c1_sq = c1.checked_mul(&c1).ok()?;
    let c2_abs = if c2.is_negative() {
        c2.neg_val()
    } else {
        c2.clone()
    };
    let c2_cube = c2_abs.checked_pow(3).ok()?;
    let a = if c1_sq.is_one() {
        r1
    } else {
        canon(&Expr::mul(vec![rat_expr(&c1_sq), r1])).ok()?
    };
    let b = if c2_cube.is_one() {
        r2
    } else {
        canon(&Expr::mul(vec![rat_expr(&c2_cube), r2])).ok()?
    };
    let same_sign = c1.is_negative() != c2.is_negative();
    Some(ExtForm2::SqrtEq { a, b, same_sign })
}

fn parse_three_cbrt(left: &Expr, right: &Expr) -> Option<ExtForm2> {
    let mut terms = Vec::new();
    for signed in collect_diff_terms(left, right) {
        let (c, 3, rad) = scaled_any_root(&signed)? else {
            return None;
        };
        let c3 = c.checked_pow(3).ok()?;
        let eff = if c3.is_one() {
            rad
        } else {
            canon(&Expr::mul(vec![rat_expr(&c3), rad])).ok()?
        };
        terms.push(eff);
    }
    if terms.len() != 3 {
        return None;
    }
    Some(ExtForm2::Three {
        u: terms.remove(0),
        v: terms.remove(0),
        w: terms.remove(0),
    })
}

fn parse_monomial_cbrt(left: &Expr, right: &Expr) -> Option<ExtForm2> {
    let (l_cube, l_has) = cube_monomial(left)?;
    let (r_cube, r_has) = cube_monomial(right)?;
    if !l_has && !r_has {
        return None;
    }
    Some(ExtForm2::Monomial {
        lhs_cube: canon(&l_cube).ok()?,
        rhs_cube: canon(&r_cube).ok()?,
    })
}

fn cube_monomial(expr: &Expr) -> Option<(Expr, bool)> {
    let mut items = Vec::new();
    flatten_mul(expr, &mut items);
    let (mut out, mut has_cbrt) = (Vec::new(), false);
    for f in items {
        if let Expr::Func(FuncKind::Root, args) = f
            && args.len() == 2
            && matches!(&args[0], Expr::Int(v) if *v == Int::from_i64(3))
        {
            has_cbrt = true;
            out.push(args[1].clone());
        } else if super::classify_helpers::contains_any_radical(f) {
            return None;
        } else {
            out.push(Expr::pow(f.clone(), Expr::int(3)));
        }
    }
    let prod = match out.len() {
        0 => Expr::int(1),
        1 => out.remove(0),
        _ => Expr::mul(out),
    };
    Some((prod, has_cbrt))
}

fn check_sqrt_eq_cbrt(
    a: &Expr,
    b: &Expr,
    same_sign: bool,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let (Some(va), Some(vb)) = (eval_rat_surd(a, var, point)?, eval_rat_surd(b, var, point)?)
    else {
        return Ok(false);
    };
    let (sa, sb) = (va.sign_real()?, vb.sign_real()?);
    if sa == Ordering::Less {
        return Ok(false);
    }
    if sa == Ordering::Equal {
        return Ok(sb == Ordering::Equal);
    }
    let expected = if same_sign {
        Ordering::Greater
    } else {
        Ordering::Less
    };
    Ok(sb == expected && va.checked_pow(3)? == vb.checked_pow(2)?)
}

fn check_three_cbrt(
    u: &Expr,
    v: &Expr,
    w: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let (Some(vu), Some(vv), Some(vw)) = (
        eval_rat_surd(u, var, point)?,
        eval_rat_surd(v, var, point)?,
        eval_rat_surd(w, var, point)?,
    ) else {
        return Ok(false);
    };
    let sum = vu.checked_add(&vv)?.checked_add(&vw)?;
    let rhs = QuadSurd::from_rat(&Rat::from_i64(27))
        .checked_mul(&vu)?
        .checked_mul(&vv)?
        .checked_mul(&vw)?;
    if sum.checked_pow(3)? != rhs {
        return Ok(false);
    }
    Ok((vu.is_zero() && vv.is_zero() && vw.is_zero()) || !(vu == vv && vv == vw))
}
