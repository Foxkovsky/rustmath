//! Additional extended radical equation shapes:
//! three square roots, sqrt-vs-cbrt, three cube roots, reciprocal roots,
//! cleared single `1/sqrt(D)` denominator + two-sqrt product, and monomial cube roots.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::alg_eq::difference;
use super::m2_radical_filter::eval_rat_surd;
use super::poly_extract::{num_error, rat_expr};

/// Additional radical equation shapes reduced to a rational/polynomial consequence.
pub(super) enum ExtForm2 {
    ThreeSqrt {
        a: Expr,
        b: Expr,
        c: Expr,
        signs: [i8; 3],
    },
    SqrtEqCbrt {
        a: Expr,
        b: Expr,
        same_sign: bool,
    },
    ThreeCbrt {
        u: Expr,
        v: Expr,
        w: Expr,
    },
    ReciprocalRoot {
        base: Expr,
        deg: i64,
        p: i64,
        roots: Vec<Rat>,
    },
    ProdTwoSqrt {
        factor: Expr,
        rad_a: Expr,
        rad_b: Option<Expr>,
        rhs: Expr,
        denom_guard: Option<Expr>,
    },
    MonomialCbrt {
        lhs_cube: Expr,
        rhs_cube: Expr,
    },
    SingleSqrtRational {
        left: Expr,
        right: Expr,
        poly: Expr,
    },
    PowerSubst {
        left: Expr,
        right: Expr,
        poly: Expr,
    },
    NestedSqrt(super::radical_nested::NestedSqrtForm),
}

/// Parses additional extended radical shapes from `left = right`.
pub(super) fn parse(left: &Expr, right: &Expr) -> Option<ExtForm2> {
    super::radical_eq_ext2_parse::parse(left, right)
}

/// Returns the polynomial/rational consequence `P(x)` for `ExtForm2`.
pub(super) fn target_polynomial(form: &ExtForm2) -> Result<Option<Expr>, Unsupported> {
    match form {
        ExtForm2::ThreeSqrt { a, b, c, .. } => {
            let sum = Expr::add(vec![
                a.clone(),
                b.clone(),
                Expr::mul(vec![Expr::int(-1), c.clone()]),
            ]);
            Ok(Some(difference(
                &Expr::pow(sum, Expr::int(2)),
                &Expr::mul(vec![Expr::int(4), a.clone(), b.clone()]),
            )))
        }
        ExtForm2::SqrtEqCbrt { a, b, .. } => Ok(Some(difference(
            &Expr::pow(a.clone(), Expr::int(3)),
            &Expr::pow(b.clone(), Expr::int(2)),
        ))),
        ExtForm2::ThreeCbrt { u, v, w } => {
            let sum = Expr::add(vec![u.clone(), v.clone(), w.clone()]);
            Ok(Some(difference(
                &Expr::pow(sum, Expr::int(3)),
                &Expr::mul(vec![Expr::int(27), u.clone(), v.clone(), w.clone()]),
            )))
        }
        ExtForm2::ReciprocalRoot {
            base,
            deg,
            p,
            roots,
        } => reciprocal_root_target(base, *deg, *p, roots),
        ExtForm2::ProdTwoSqrt {
            factor,
            rad_a,
            rad_b,
            rhs,
            ..
        } => {
            let mut lhs = vec![Expr::pow(factor.clone(), Expr::int(2)), rad_a.clone()];
            if let Some(rb) = rad_b {
                lhs.push(rb.clone());
            }
            Ok(Some(difference(
                &Expr::mul(lhs),
                &Expr::pow(rhs.clone(), Expr::int(2)),
            )))
        }
        ExtForm2::MonomialCbrt { lhs_cube, rhs_cube } => Ok(Some(difference(lhs_cube, rhs_cube))),
        ExtForm2::SingleSqrtRational { poly, .. } | ExtForm2::PowerSubst { poly, .. } => {
            Ok(Some(poly.clone()))
        }
        ExtForm2::NestedSqrt(nested) => super::radical_nested::target_polynomial(nested),
    }
}

/// Exact `QuadSurd` satisfaction check for `ExtForm2` candidates.
pub(super) fn satisfies_surd(
    form: &ExtForm2,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    match form {
        ExtForm2::ThreeSqrt { a, b, c, signs } => check_three_sqrt(a, b, c, *signs, var, point),
        ExtForm2::SqrtEqCbrt { a, b, same_sign } => {
            check_sqrt_eq_cbrt(a, b, *same_sign, var, point)
        }
        ExtForm2::ThreeCbrt { u, v, w } => check_three_cbrt(u, v, w, var, point),
        ExtForm2::ReciprocalRoot {
            base,
            deg,
            p,
            roots,
        } => check_reciprocal_root(base, *deg, *p, roots, var, point),
        ExtForm2::ProdTwoSqrt {
            factor,
            rad_a,
            rad_b,
            rhs,
            denom_guard,
        } => check_prod_two_sqrt(
            factor,
            rad_a,
            rad_b.as_ref(),
            rhs,
            denom_guard.as_ref(),
            var,
            point,
        ),
        ExtForm2::MonomialCbrt { lhs_cube, rhs_cube } => {
            let (Some(l), Some(r)) = (
                eval_rat_surd(lhs_cube, var, point)?,
                eval_rat_surd(rhs_cube, var, point)?,
            ) else {
                return Ok(false);
            };
            Ok(l == r)
        }
        ExtForm2::SingleSqrtRational { left, right, .. } => {
            let (Some(l), Some(r)) = (
                crate::verify::eval_at_point(left, var, point),
                crate::verify::eval_at_point(right, var, point),
            ) else {
                return Ok(false);
            };
            Ok(l == r)
        }
        ExtForm2::PowerSubst { left, right, .. } => {
            super::radical_power_subst::check_power_subst_surd(left, right, var, point)
        }
        ExtForm2::NestedSqrt(nested) => super::radical_nested::satisfies_surd(nested, var, point),
    }
}

fn reciprocal_root_target(
    base: &Expr,
    deg: i64,
    p: i64,
    roots: &[Rat],
) -> Result<Option<Expr>, Unsupported> {
    if roots.is_empty() {
        return Ok(Some(Expr::int(1)));
    }
    let d = i32::try_from(deg).map_err(|_| Unsupported::OutOfScope("nested_radicals"))?;
    let bp = if p == 1 {
        base.clone()
    } else {
        Expr::pow(base.clone(), Expr::int(p))
    };
    let mut factors = Vec::with_capacity(roots.len());
    for t in roots {
        let td = t.checked_pow(d).map_err(num_error)?;
        factors.push(difference(&bp, &rat_expr(&td)));
    }
    Ok(Some(if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    }))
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

fn check_three_sqrt(
    a: &Expr,
    b: &Expr,
    c: &Expr,
    signs: [i8; 3],
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let (Some(va), Some(vb), Some(vc)) = (
        eval_rat_surd(a, var, point)?,
        eval_rat_surd(b, var, point)?,
        eval_rat_surd(c, var, point)?,
    ) else {
        return Ok(false);
    };
    let vals = [va, vb, vc];
    if vals
        .iter()
        .any(|v| v.sign_real().ok() == Some(Ordering::Less))
    {
        return Ok(false);
    }
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    for (v, s) in vals.into_iter().zip(signs) {
        if s > 0 {
            pos.push(v);
        } else {
            neg.push(v);
        }
    }
    if pos.is_empty() || neg.is_empty() {
        return Ok(pos.iter().chain(neg.iter()).all(QuadSurd::is_zero));
    }
    let (pair, single) = if pos.len() == 2 {
        ((&pos[0], &pos[1]), &neg[0])
    } else {
        ((&neg[0], &neg[1]), &pos[0])
    };
    let diff = single.checked_sub(pair.0)?.checked_sub(pair.1)?;
    if diff.sign_real()? == Ordering::Less {
        return Ok(false);
    }
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    Ok(diff.checked_pow(2)? == four.checked_mul(pair.0)?.checked_mul(pair.1)?)
}

fn check_reciprocal_root(
    base: &Expr,
    deg: i64,
    p: i64,
    roots: &[Rat],
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let Some(val) = eval_rat_surd(base, var, point)? else {
        return Ok(false);
    };
    let s = val.sign_real()?;
    if s == Ordering::Equal || (deg % 2 == 0 && s == Ordering::Less) {
        return Ok(false);
    }
    let pu = u32::try_from(p).map_err(|_| Unsupported::OutOfScope("nested_radicals"))?;
    let di = i32::try_from(deg).map_err(|_| Unsupported::OutOfScope("nested_radicals"))?;
    let vp = val.checked_pow(pu)?;
    for t in roots {
        let sign_ok = if deg % 2 == 0 || p % 2 == 0 {
            t.is_positive()
        } else {
            (s == Ordering::Greater && t.is_positive()) || (s == Ordering::Less && t.is_negative())
        };
        if !sign_ok {
            continue;
        }
        let td = QuadSurd::from_rat(&t.checked_pow(di).map_err(num_error)?);
        if vp == td {
            return Ok(true);
        }
    }
    Ok(false)
}

fn check_prod_two_sqrt(
    factor: &Expr,
    rad_a: &Expr,
    rad_b: Option<&Expr>,
    rhs: &Expr,
    denom_guard: Option<&Expr>,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    if let Some(d) = denom_guard {
        let Some(vd) = eval_rat_surd(d, var, point)? else {
            return Ok(false);
        };
        if vd.sign_real()? != Ordering::Greater {
            return Ok(false);
        }
    }
    let (Some(vf), Some(va), Some(vr)) = (
        eval_rat_surd(factor, var, point)?,
        eval_rat_surd(rad_a, var, point)?,
        eval_rat_surd(rhs, var, point)?,
    ) else {
        return Ok(false);
    };
    if va.sign_real()? == Ordering::Less {
        return Ok(false);
    }
    let mut prod_rad = va;
    if let Some(rb) = rad_b {
        let Some(vb) = eval_rat_surd(rb, var, point)? else {
            return Ok(false);
        };
        if vb.sign_real()? == Ordering::Less {
            return Ok(false);
        }
        prod_rad = prod_rad.checked_mul(&vb)?;
    }
    if vf.is_zero() || prod_rad.is_zero() {
        return Ok(vr.is_zero());
    }
    if vf.sign_real()? != vr.sign_real()? {
        return Ok(false);
    }
    Ok(vf.checked_pow(2)?.checked_mul(&prod_rad)? == vr.checked_pow(2)?)
}
