//! Extended 3x3 nonlinear system reductions (school & competition algebra):
//! - Pairwise-product multiplicative systems: `x*y = a, y*z = b, z*x = c`
//! - Vieta elementary-symmetric systems: `x + y + z = s1, x*y + y*z + z*x = s2, x*y*z = s3`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::alg_eq::real_roots;
use super::m2_sys_nonlinear_forms::{Family, Reduction, push_tuple, simpl};
use super::poly_extract::{num_error, rat_expr};

/// Tries 3x3 multiplicative and Vieta elementary-symmetric reductions.
pub(super) fn reduce_ext_3x3(
    vars: &[SymbolId],
    residuals: &[Expr],
) -> Result<Option<Reduction>, Unsupported> {
    let [x, y, z] = vars else { return Ok(None) };
    let [r0, r1, r2] = residuals else {
        return Ok(None);
    };
    let (Some(p0), Some(p1), Some(p2)) = (
        MultiPoly::from_expr(r0)?,
        MultiPoly::from_expr(r1)?,
        MultiPoly::from_expr(r2)?,
    ) else {
        return Ok(None);
    };
    let polys = [p0, p1, p2];
    if let Some(red) = pairwise_product_3x3(x, y, z, &polys)? {
        return Ok(Some(red));
    }
    vieta_symmetric_3x3(x, y, z, &polys)
}

fn mon(pairs: &[(&SymbolId, u32)]) -> BTreeMap<SymbolId, u32> {
    pairs
        .iter()
        .filter(|(_, p)| *p > 0)
        .map(|(v, p)| ((*v).clone(), *p))
        .collect()
}

fn match_pair_prod(p: &MultiPoly, a: &SymbolId, b: &SymbolId) -> Option<Rat> {
    let terms = p.terms();
    let coeff = terms.get(&mon(&[(a, 1), (b, 1)]))?;
    if coeff.is_zero() {
        return None;
    }
    let c = terms.get(&BTreeMap::new()).cloned().unwrap_or_default();
    if terms.len() != 1 + usize::from(!c.is_zero()) {
        return None;
    }
    c.neg_val().checked_div(coeff).ok()
}

fn parse_pairwise_abc(
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    polys: &[MultiPoly; 3],
) -> Option<(Rat, Rat, Rat)> {
    let (mut p_xy, mut p_yz, mut p_zx) = (None, None, None);
    for p in polys {
        if let Some(v) = match_pair_prod(p, x, y)
            && p_xy.is_none()
        {
            p_xy = Some(v);
        } else if let Some(v) = match_pair_prod(p, y, z)
            && p_yz.is_none()
        {
            p_yz = Some(v);
        } else if let Some(v) = match_pair_prod(p, z, x)
            && p_zx.is_none()
        {
            p_zx = Some(v);
        } else {
            return None;
        }
    }
    let (a, b, c) = (p_xy?, p_yz?, p_zx?);
    (!a.is_zero() && !b.is_zero() && !c.is_zero()).then_some((a, b, c))
}

fn pairwise_product_3x3(
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    polys: &[MultiPoly; 3],
) -> Result<Option<Reduction>, Unsupported> {
    let Some((a, b, c)) = parse_pairwise_abc(x, y, z, polys) else {
        return Ok(None);
    };
    let x_sq = a
        .checked_mul(&c)
        .and_then(|ac| ac.checked_div(&b))
        .map_err(num_error)?;
    let reduced = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::pow(Expr::Symbol(x.clone()), Expr::int(2)),
            rat_expr(&x_sq.neg_val()),
        ]),
        Expr::int(0),
    );
    if x_sq.is_negative() {
        return Ok(Some(empty_reduction(reduced, x, 2)));
    }
    build_pairwise_tuples(x, y, z, &a, &c, &x_sq, reduced)
}

fn build_pairwise_tuples(
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    a: &Rat,
    c: &Rat,
    x_sq: &Rat,
    reduced: Expr,
) -> Result<Option<Reduction>, Unsupported> {
    let x_pos = QuadSurd::from_sqrt_rat(x_sq)?;
    let y_pos = QuadSurd::from_rat(a).checked_div(&x_pos)?;
    let z_pos = QuadSurd::from_rat(c).checked_div(&x_pos)?;
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let (x_neg, y_neg, z_neg) = (
        x_pos.checked_mul(&neg_one)?,
        y_pos.checked_mul(&neg_one)?,
        z_pos.checked_mul(&neg_one)?,
    );
    let vars = [x.clone(), y.clone(), z.clone()];
    let mut tuples = Vec::with_capacity(2);
    for (vx, vy, vz) in [(&x_neg, &y_neg, &z_neg), (&x_pos, &y_pos, &z_pos)] {
        let (Some(ex), Some(ey), Some(ez)) = (
            simpl(&vx.to_expr()),
            simpl(&vy.to_expr()),
            simpl(&vz.to_expr()),
        ) else {
            return Ok(None);
        };
        let mut t = BTreeMap::new();
        t.insert(x.clone(), ex);
        t.insert(y.clone(), ey);
        t.insert(z.clone(), ez);
        push_tuple(&mut tuples, &vars, t);
    }
    let roots = vec![
        simpl(&x_neg.to_expr()).ok_or(Unsupported::OutOfScope("surd"))?,
        simpl(&x_pos.to_expr()).ok_or(Unsupported::OutOfScope("surd"))?,
    ];
    Ok(Some(Reduction {
        derivation: None,
        reduced,
        var: x.clone(),
        roots,
        tuples,
        guards: Vec::new(),
        degree: 2,
        family: Family::Symmetric,
    }))
}

fn match_scaled_sum(p: &MultiPoly, keys: &[BTreeMap<SymbolId, u32>]) -> Option<Rat> {
    let terms = p.terms();
    let lead = terms.get(&keys[0])?;
    if lead.is_zero() || keys[1..].iter().any(|k| terms.get(k) != Some(lead)) {
        return None;
    }
    let c = terms.get(&BTreeMap::new()).cloned().unwrap_or_default();
    if terms.len() != keys.len() + usize::from(!c.is_zero()) {
        return None;
    }
    c.neg_val().checked_div(lead).ok()
}

fn parse_vieta_s123(
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    polys: &[MultiPoly; 3],
) -> Option<(Rat, Rat, Rat)> {
    let e1 = [mon(&[(x, 1)]), mon(&[(y, 1)]), mon(&[(z, 1)])];
    let e2 = [
        mon(&[(x, 1), (y, 1)]),
        mon(&[(y, 1), (z, 1)]),
        mon(&[(z, 1), (x, 1)]),
    ];
    let e3 = [mon(&[(x, 1), (y, 1), (z, 1)])];
    let (mut s1, mut s2, mut s3) = (None, None, None);
    for p in polys {
        if let Some(v) = match_scaled_sum(p, &e1)
            && s1.is_none()
        {
            s1 = Some(v);
        } else if let Some(v) = match_scaled_sum(p, &e2)
            && s2.is_none()
        {
            s2 = Some(v);
        } else if let Some(v) = match_scaled_sum(p, &e3)
            && s3.is_none()
        {
            s3 = Some(v);
        } else {
            return None;
        }
    }
    Some((s1?, s2?, s3?))
}

fn vieta_symmetric_3x3(
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    polys: &[MultiPoly; 3],
) -> Result<Option<Reduction>, Unsupported> {
    let Some((s1, s2, s3)) = parse_vieta_s123(x, y, z, polys) else {
        return Ok(None);
    };
    let cubic = UniPoly::from_coeffs(vec![s3.neg_val(), s2, s1.neg_val(), Rat::one()])?;
    let reduced = Expr::rel(RelOp::Eq, cubic.to_expr(x), Expr::int(0));
    let extraction = real_roots(&cubic)?;
    if extraction.unresolved_real {
        return Ok(None);
    }
    let root_list = extraction.roots;
    let mut expanded = Vec::with_capacity(3);
    for (r_expr, mult) in &root_list {
        for _ in 0..*mult {
            expanded.push(r_expr.clone());
        }
    }
    if expanded.len() != 3 {
        return Ok(Some(empty_reduction(reduced, x, 3)));
    }
    build_vieta_tuples(x, y, z, &expanded, &root_list, reduced)
}

fn build_vieta_tuples(
    x: &SymbolId,
    y: &SymbolId,
    z: &SymbolId,
    expanded: &[Expr],
    root_list: &[(Expr, u8)],
    reduced: Expr,
) -> Result<Option<Reduction>, Unsupported> {
    let vars = [x.clone(), y.clone(), z.clone()];
    let perms = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let mut tuples = Vec::new();
    for [i, j, k] in perms {
        let (Some(ex), Some(ey), Some(ez)) = (
            simpl(&expanded[i]),
            simpl(&expanded[j]),
            simpl(&expanded[k]),
        ) else {
            return Ok(None);
        };
        let mut t = BTreeMap::new();
        t.insert(x.clone(), ex);
        t.insert(y.clone(), ey);
        t.insert(z.clone(), ez);
        push_tuple(&mut tuples, &vars, t);
    }
    let roots = root_list
        .iter()
        .map(|(e, _)| simpl(e))
        .collect::<Option<Vec<_>>>()
        .ok_or(Unsupported::OutOfScope("surd"))?;
    Ok(Some(Reduction {
        derivation: None,
        reduced,
        var: x.clone(),
        roots,
        tuples,
        guards: Vec::new(),
        degree: 3,
        family: Family::Symmetric,
    }))
}

fn empty_reduction(reduced: Expr, var: &SymbolId, degree: u8) -> Reduction {
    Reduction {
        derivation: None,
        reduced,
        var: var.clone(),
        roots: Vec::new(),
        tuples: Vec::new(),
        guards: Vec::new(),
        degree,
        family: Family::NoSolution,
    }
}
