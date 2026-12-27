//! Independent TCB radical arithmetic, bivariate polynomials, and certified
//! Sturm root extraction for `param_v43_sys_deriv_verify`.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, RelOp};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::{exact_eval, interval_roots, sturm};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct VRad {
    pub(super) base: QuadSurd,
    pub(super) coeff: QuadSurd,
    pub(super) rad: QuadSurd,
}

impl VRad {
    pub(super) fn from_surd(value: QuadSurd) -> Self {
        Self {
            base: value,
            coeff: QuadSurd::from_rat(&Rat::zero()),
            rad: QuadSurd::from_rat(&Rat::one()),
        }
    }

    pub(super) fn from_rat(value: &Rat) -> Self {
        Self::from_surd(QuadSurd::from_rat(value))
    }

    pub(super) fn new(base: QuadSurd, coeff: QuadSurd, rad: QuadSurd) -> Option<Self> {
        let rs = rad.sign_real().ok()?;
        if rs == Ordering::Less {
            return None;
        }
        if coeff.is_zero() || rs == Ordering::Equal {
            return Some(Self::from_surd(base));
        }
        if rad.b().is_zero() && rad.a().is_one() {
            return Some(Self::from_surd(base.checked_add(&coeff).ok()?));
        }
        Some(Self { base, coeff, rad })
    }

    pub(super) fn as_surd(&self) -> Option<QuadSurd> {
        if self.coeff.is_zero() || self.rad.is_zero() {
            return Some(self.base.clone());
        }
        if self.base.b().is_zero() && self.coeff.b().is_zero() && self.rad.b().is_zero() {
            let sq = QuadSurd::from_sqrt_rat(self.rad.a()).ok()?;
            return self
                .base
                .checked_add(&self.coeff.checked_mul(&sq).ok()?)
                .ok();
        }
        None
    }
}

pub(super) type VBiPoly = crate::poly::bivariate::BiPoly<6>;

pub(super) fn sign_one_sqrt(a: &QuadSurd, b: &QuadSurd, r: &QuadSurd) -> Option<Ordering> {
    let rs = r.sign_real().ok()?;
    if rs == Ordering::Less {
        return None;
    }
    if b.is_zero() || rs == Ordering::Equal {
        return a.sign_real().ok();
    }
    let (sa, sb) = (a.sign_real().ok()?, b.sign_real().ok()?);
    if sa == Ordering::Equal || sa == sb {
        return Some(sb);
    }
    let a2 = a.checked_mul(a).ok()?;
    let b2r = b.checked_mul(b).ok()?.checked_mul(r).ok()?;
    Some(match a2.checked_sub(&b2r).ok()?.sign_real().ok()? {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => sa,
        Ordering::Less => sb,
    })
}

fn sign_two_sqrts(y: &QuadSurd, d1: &QuadSurd, z: &QuadSurd, d2: &QuadSurd) -> Option<Ordering> {
    let (s1, s2) = (d1.sign_real().ok()?, d2.sign_real().ok()?);
    if s1 == Ordering::Less || s2 == Ordering::Less {
        return None;
    }
    let sy = if s1 == Ordering::Equal {
        Ordering::Equal
    } else {
        y.sign_real().ok()?
    };
    let sz = if s2 == Ordering::Equal {
        Ordering::Equal
    } else {
        z.sign_real().ok()?
    };
    if sy == Ordering::Equal {
        return Some(sz);
    }
    if sz == Ordering::Equal || sy == sz {
        return Some(sy);
    }
    let lhs = y.checked_mul(y).ok()?.checked_mul(d1).ok()?;
    let rhs = z.checked_mul(z).ok()?.checked_mul(d2).ok()?;
    Some(match lhs.checked_sub(&rhs).ok()?.sign_real().ok()? {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => sy,
        Ordering::Less => sz,
    })
}

pub(super) fn cmp_vrad(lhs: &VRad, rhs: &VRad) -> Option<Ordering> {
    let x = lhs.base.checked_sub(&rhs.base).ok()?;
    let y = lhs.coeff.clone();
    let z = rhs
        .coeff
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
        .ok()?;
    if z.is_zero() || rhs.rad.is_zero() {
        return sign_one_sqrt(&x, &y, &lhs.rad);
    }
    if y.is_zero() || lhs.rad.is_zero() {
        return sign_one_sqrt(&x, &z, &rhs.rad);
    }
    if lhs.rad == rhs.rad {
        return sign_one_sqrt(&x, &y.checked_add(&z).ok()?, &lhs.rad);
    }
    let su = sign_two_sqrts(&y, &lhs.rad, &z, &rhs.rad)?;
    if su == Ordering::Equal {
        return x.sign_real().ok();
    }
    let sx = x.sign_real().ok()?;
    if sx == Ordering::Equal || sx == su {
        return Some(su);
    }
    let p_part = y
        .checked_mul(&y)
        .ok()?
        .checked_mul(&lhs.rad)
        .ok()?
        .checked_add(&z.checked_mul(&z).ok()?.checked_mul(&rhs.rad).ok()?)
        .ok()?
        .checked_sub(&x.checked_mul(&x).ok()?)
        .ok()?;
    let q_part = QuadSurd::from_rat(&Rat::from_i64(2))
        .checked_mul(&y)
        .ok()?
        .checked_mul(&z)
        .ok()?;
    let r_part = lhs.rad.checked_mul(&rhs.rad).ok()?;
    Some(match sign_one_sqrt(&p_part, &q_part, &r_part)? {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => su,
        Ordering::Less => sx,
    })
}

pub(super) fn certified_tcb_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.degree().is_none_or(|d| d == 0) {
        return Some(Vec::new());
    }
    let expected = sturm::real_root_count(poly).ok()?;
    if expected == 0 {
        return Some(Vec::new());
    }
    let roots = interval_roots::roots_of(poly)?;
    let sorted = interval_roots::sorted_critical(roots)?;
    (sorted.len() == expected).then_some(sorted)
}

pub(super) fn v_rel_holds(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}

pub(super) fn v_flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

pub(super) fn v_const_rat(expr: &Expr) -> Option<Rat> {
    exact_eval::constant_rational(expr)
}

pub(super) fn v_int_to_rat(n: i64) -> Rat {
    Rat::from_int(Int::from_i64(n))
}

pub(super) fn v_rat_to_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) use crate::poly::parameter::add_cut as push_crit;

pub(super) fn sign_poly_at_vrad(coeffs: &[QuadSurd], x: &VRad) -> Option<Ordering> {
    let mut acc_a = QuadSurd::from_rat(&Rat::zero());
    let mut acc_b = QuadSurd::from_rat(&Rat::zero());
    for c in coeffs.iter().rev() {
        let next_a = acc_a
            .checked_mul(&x.base)
            .ok()?
            .checked_add(&acc_b.checked_mul(&x.coeff).ok()?.checked_mul(&x.rad).ok()?)
            .ok()?
            .checked_add(c)
            .ok()?;
        let next_b = acc_a
            .checked_mul(&x.coeff)
            .ok()?
            .checked_add(&acc_b.checked_mul(&x.base).ok()?)
            .ok()?;
        acc_a = next_a;
        acc_b = next_b;
    }
    sign_one_sqrt(&acc_a, &acc_b, &x.rad)
}
