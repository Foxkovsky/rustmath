//! Independent TCB verification of 2D polar, 3D cylindrical, and 3D spherical coordinate changes.
#![forbid(unsafe_code)]

use crate::ast::{Constraint, Domain, Expr, FuncKind, MathConst, Obligation, Step, SymbolId};
use crate::poly::multivar::MultiPoly;

use super::super::{Axis, Ctx, split};
use crate::verify::{calc_deriv_equiv, diff, domain_check, exact_eval, trig_equiv};

fn sq(x: &Expr) -> Expr {
    Expr::pow(x.clone(), Expr::int(2))
}

fn same_poly(a: &Expr, b: &Expr) -> bool {
    trig_equiv::equivalent(a, b)
        || match (
            MultiPoly::from_expr(a).ok().flatten(),
            MultiPoly::from_expr(b).ok().flatten(),
        ) {
            (Some(pa), Some(pb)) => pa == pb,
            _ => false,
        }
}

fn is_sqrt_of(expr: &Expr, rad: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 && same_poly(&args[0], rad))
}

fn is_neg_sqrt_of(expr: &Expr, rad: &Expr) -> bool {
    if let Expr::Mul(xs) = expr
        && xs.len() == 2
        && xs
            .iter()
            .any(|x| exact_eval::constant_rational(x) == Some(crate::num::Rat::from_i64(-1)))
        && xs.iter().any(|x| is_sqrt_of(x, rad))
    {
        return true;
    }
    false
}

fn pi_frac(n: i64, d: i64) -> Expr {
    Expr::mul(vec![Expr::rat(n, d), Expr::Const(MathConst::Pi)])
}

/// Verifies a coordinate-transform step (`before == original_problem`, `IntegralStep { subst: None }`).
pub(super) fn verify_coord_step(ctx: &Ctx<'_>, step: &Step) -> Option<bool> {
    if &step.before != ctx.original_problem
        || !matches!(step.obligation, Obligation::IntegralStep { subst: None })
    {
        return None;
    }
    match step.args.as_slice() {
        [x_m, y_m, jac] => verify_polar_or_cyl(ctx, step, x_m, y_m, jac),
        [x_m, y_m, z_m, jac] => verify_spherical(ctx, step, x_m, y_m, z_m, jac),
        _ => None,
    }
}

fn jacobian_2d(x: &Expr, y: &Expr, r: &SymbolId, th: &SymbolId, jac: &Expr) -> bool {
    let (Ok(xr), Ok(xt), Ok(yr), Ok(yt)) = (
        diff::differentiate(x, r),
        diff::differentiate(x, th),
        diff::differentiate(y, r),
        diff::differentiate(y, th),
    ) else {
        return false;
    };
    let det = Expr::add(vec![
        Expr::mul(vec![xr, yt]),
        Expr::mul(vec![Expr::int(-1), xt, yr]),
    ]);
    trig_equiv::equivalent(&det, jac)
}

fn jacobian_3d(
    x: &Expr,
    y: &Expr,
    z: &Expr,
    rho: &SymbolId,
    phi: &SymbolId,
    th: &SymbolId,
    jac: &Expr,
) -> bool {
    let grad = |f: &Expr| -> Option<[Expr; 3]> {
        Some([
            diff::differentiate(f, rho).ok()?,
            diff::differentiate(f, phi).ok()?,
            diff::differentiate(f, th).ok()?,
        ])
    };
    let (Some([xr, xp, xt]), Some([yr, yp, yt]), Some([zr, zp, zt])) = (grad(x), grad(y), grad(z))
    else {
        return false;
    };
    let det2 = |a: Expr, b: Expr, c: Expr, d: Expr| {
        Expr::add(vec![
            Expr::mul(vec![a, d]),
            Expr::mul(vec![Expr::int(-1), b, c]),
        ])
    };
    let c1 = Expr::mul(vec![
        xr,
        det2(yp.clone(), yt.clone(), zp.clone(), zt.clone()),
    ]);
    let c2 = Expr::mul(vec![
        Expr::int(-1),
        xp,
        det2(yr.clone(), yt, zr.clone(), zt),
    ]);
    let c3 = Expr::mul(vec![xt, det2(yr, yp, zr, zp)]);
    let det = Expr::add(vec![c1, c2, c3]);
    let neg_det = Expr::mul(vec![Expr::int(-1), det.clone()]);
    trig_equiv::equivalent(&det, jac)
        || trig_equiv::equivalent(&neg_det, jac)
        || trig_poly_equiv(&det, jac, &[phi, th])
        || trig_poly_equiv(&neg_det, jac, &[phi, th])
}

/// Exact algebraic equivalence modulo `cos(a)^2 + sin(a)^2 = 1` for listed angles.
fn trig_poly_equiv(lhs: &Expr, rhs: &Expr, angles: &[&SymbolId]) -> bool {
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    let Ok(Some(mut poly)) = MultiPoly::from_expr(&replace_trig_syms(&diff, angles)) else {
        return false;
    };
    for &ang in angles {
        let c = SymbolId::new(format!("__cos_{}", ang.as_str()));
        let s = SymbolId::new(format!("__sin_{}", ang.as_str()));
        let sub = Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), sq(&Expr::Symbol(s))]),
        ]);
        let Ok(Some(sub_poly)) = MultiPoly::from_expr(&sub) else {
            return false;
        };
        poly = reduce_sq(poly, &c, &sub_poly);
    }
    poly.is_zero()
}

fn replace_trig_syms(expr: &Expr, angles: &[&SymbolId]) -> Expr {
    match expr {
        Expr::Func(k @ (FuncKind::Cos | FuncKind::Sin), args) if matches!(args.as_slice(), [Expr::Symbol(s)] if angles.contains(&s)) =>
        {
            let tag = if *k == FuncKind::Cos {
                "__cos_"
            } else {
                "__sin_"
            };
            if let Expr::Symbol(s) = &args[0] {
                return Expr::Symbol(SymbolId::new(format!("{tag}{}", s.as_str())));
            }
            expr.clone()
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| replace_trig_syms(x, angles)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| replace_trig_syms(x, angles)).collect()),
        Expr::Pow(b, e) => Expr::pow(replace_trig_syms(b, angles), replace_trig_syms(e, angles)),
        other => other.clone(),
    }
}

fn reduce_sq(poly: MultiPoly, var: &SymbolId, replacement: &MultiPoly) -> MultiPoly {
    let Ok(Some(vp)) = MultiPoly::from_expr(&Expr::Symbol(var.clone())) else {
        return poly;
    };
    let mut acc = MultiPoly::zero();
    for (deg, coeff) in poly.coeffs_in(var) {
        let Ok(pow_rep) = replacement.checked_pow(deg / 2) else {
            return poly;
        };
        let Ok(mut term) = coeff.checked_mul(&pow_rep) else {
            return poly;
        };
        if deg % 2 == 1 {
            let Ok(t2) = term.checked_mul(&vp) else {
                return poly;
            };
            term = t2;
        }
        let Ok(next) = acc.checked_add(&term) else {
            return poly;
        };
        acc = next;
    }
    acc
}

fn verify_polar_or_cyl(
    ctx: &Ctx<'_>,
    step: &Step,
    x_m: &Expr,
    y_m: &Expr,
    jac: &Expr,
) -> Option<bool> {
    let (ax, s1) = split(&step.before)?;
    let (ay, b_rest) = split(s1)?;
    let (ath, a1) = split(&step.after)?;
    let (ar, a_rest) = split(a1)?;
    if !jacobian_2d(x_m, y_m, ar.var, ath.var, jac) {
        return Some(false);
    }
    let mut dom = ctx.active_domain.clone();
    dom.insert(Constraint::Positive(Expr::Symbol(ar.var.clone())));
    let subst_xy = |e: &Expr| {
        let s1 = domain_check::substitute_expr(e, ax.var, x_m);
        domain_check::substitute_expr(&s1, ay.var, y_m)
    };
    if let (Some((az_b, b_body)), Some((az_a, a_body))) = (split(b_rest), split(a_rest)) {
        // 3D cylindrical
        if az_b.var != az_a.var {
            return Some(false);
        }
        if !cyl_xy_region_matches(&ax, &ay, &ath, &ar, ctx.active_domain) {
            return Some(false);
        }
        let z_lo_ok = equiv_with_trig(&subst_xy(az_b.lo), az_a.lo, &dom);
        let z_hi_ok = equiv_with_trig(&subst_xy(az_b.hi), az_a.hi, &dom);
        let expected_body = Expr::mul(vec![subst_xy(b_body), jac.clone()]);
        return Some(z_lo_ok && z_hi_ok && equiv_with_trig(&expected_body, a_body, &dom));
    }
    if matches!(b_rest, Expr::Integral { .. }) || matches!(a_rest, Expr::Integral { .. }) {
        return Some(false);
    }
    if !polar_xy_region_matches(&ax, &ay, &ath, &ar, ctx.active_domain) {
        return Some(false);
    }
    let expected_body = Expr::mul(vec![subst_xy(b_rest), jac.clone()]);
    Some(equiv_with_trig(&expected_body, a_rest, &dom))
}

fn verify_spherical(
    ctx: &Ctx<'_>,
    step: &Step,
    x_m: &Expr,
    y_m: &Expr,
    z_m: &Expr,
    jac: &Expr,
) -> Option<bool> {
    let (ax, s1) = split(&step.before)?;
    let (ay, s2) = split(s1)?;
    let (az, b_body) = split(s2)?;
    let (ath, a1) = split(&step.after)?;
    let (aph, a2) = split(a1)?;
    let (arh, a_body) = split(a2)?;
    if matches!(b_body, Expr::Integral { .. }) || matches!(a_body, Expr::Integral { .. }) {
        return Some(false);
    }
    if !jacobian_3d(x_m, y_m, z_m, arh.var, aph.var, ath.var, jac) {
        return Some(false);
    }
    if !spherical_region_matches(&ax, &ay, &az, &ath, &aph, &arh, ctx.active_domain) {
        return Some(false);
    }
    let mut dom = ctx.active_domain.clone();
    dom.insert(Constraint::Positive(Expr::Symbol(arh.var.clone())));
    let s1 = domain_check::substitute_expr(b_body, ax.var, x_m);
    let s2 = domain_check::substitute_expr(&s1, ay.var, y_m);
    let s3 = domain_check::substitute_expr(&s2, az.var, z_m);
    let expected_body = Expr::mul(vec![s3, jac.clone()]);
    Some(equiv_with_trig(&expected_body, a_body, &dom))
}

fn pos_in_domain(expr: &Expr, dom: &Domain) -> bool {
    if exact_eval::is_provably_positive_const(expr) {
        return true;
    }
    dom.constraints
        .contains(&Constraint::Positive(expr.clone()))
}

fn polar_xy_region_matches(
    ax: &Axis<'_>,
    ay: &Axis<'_>,
    ath: &Axis<'_>,
    ar: &Axis<'_>,
    dom: &Domain,
) -> bool {
    let x = Expr::Symbol(ax.var.clone());
    let th = Expr::Symbol(ath.var.clone());
    if ax.lo != &Expr::int(0) || ar.lo != &Expr::int(0) {
        return false;
    }
    // Quarter disk
    let cap = Expr::add(vec![sq(ar.hi), Expr::mul(vec![Expr::int(-1), sq(&x)])]);
    if ay.lo == &Expr::int(0)
        && trig_equiv::equivalent(ax.hi, ar.hi)
        && is_sqrt_of(ay.hi, &cap)
        && ath.lo == &Expr::int(0)
        && trig_equiv::equivalent(ath.hi, &pi_frac(1, 2))
        && pos_in_domain(ar.hi, dom)
    {
        return true;
    }
    // Sector [π/3, π/2]
    let sqrt3_x = Expr::mul(vec![
        Expr::func(FuncKind::Sqrt, vec![Expr::int(3)]),
        x.clone(),
    ]);
    if trig_equiv::equivalent(ax.hi, &Expr::mul(vec![Expr::rat(1, 2), ar.hi.clone()]))
        && trig_equiv::equivalent(ay.lo, &sqrt3_x)
        && is_sqrt_of(ay.hi, &cap)
        && trig_equiv::equivalent(ath.lo, &pi_frac(1, 3))
        && trig_equiv::equivalent(ath.hi, &pi_frac(1, 2))
        && pos_in_domain(ar.hi, dom)
    {
        return true;
    }
    // Offset disk: x in [0, D], y in [0, sqrt(Dx - x^2)] => θ in [0, π/2], r in [0, D cos θ]
    let offset_cap = Expr::add(vec![
        Expr::mul(vec![ax.hi.clone(), x.clone()]),
        Expr::mul(vec![Expr::int(-1), sq(&x)]),
    ]);
    let d_cos = Expr::mul(vec![ax.hi.clone(), Expr::func(FuncKind::Cos, vec![th])]);
    ay.lo == &Expr::int(0)
        && is_sqrt_of(ay.hi, &offset_cap)
        && ath.lo == &Expr::int(0)
        && trig_equiv::equivalent(ath.hi, &pi_frac(1, 2))
        && trig_equiv::equivalent(ar.hi, &d_cos)
        && pos_in_domain(ax.hi, dom)
}

fn cyl_xy_region_matches(
    ax: &Axis<'_>,
    ay: &Axis<'_>,
    ath: &Axis<'_>,
    ar: &Axis<'_>,
    dom: &Domain,
) -> bool {
    let x = Expr::Symbol(ax.var.clone());
    if ar.lo != &Expr::int(0) || ath.lo != &Expr::int(0) || !pos_in_domain(ar.hi, dom) {
        return false;
    }
    let cap = Expr::add(vec![sq(ar.hi), Expr::mul(vec![Expr::int(-1), sq(&x)])]);
    let neg_r = Expr::mul(vec![Expr::int(-1), ar.hi.clone()]);
    let full = trig_equiv::equivalent(ax.lo, &neg_r)
        && trig_equiv::equivalent(ax.hi, ar.hi)
        && is_neg_sqrt_of(ay.lo, &cap)
        && is_sqrt_of(ay.hi, &cap)
        && trig_equiv::equivalent(ath.hi, &pi_frac(2, 1));
    let quarter = ax.lo == &Expr::int(0)
        && trig_equiv::equivalent(ax.hi, ar.hi)
        && ay.lo == &Expr::int(0)
        && is_sqrt_of(ay.hi, &cap)
        && trig_equiv::equivalent(ath.hi, &pi_frac(1, 2));
    full || quarter
}

fn spherical_region_matches(
    ax: &Axis<'_>,
    ay: &Axis<'_>,
    az: &Axis<'_>,
    ath: &Axis<'_>,
    aph: &Axis<'_>,
    arh: &Axis<'_>,
    dom: &Domain,
) -> bool {
    if ax.lo != &Expr::int(0)
        || ay.lo != &Expr::int(0)
        || ath.lo != &Expr::int(0)
        || aph.lo != &Expr::int(0)
        || arh.lo != &Expr::int(0)
        || !trig_equiv::equivalent(ath.hi, &pi_frac(1, 2))
        || !pos_in_domain(arh.hi, dom)
    {
        return false;
    }
    let x = Expr::Symbol(ax.var.clone());
    let y = Expr::Symbol(ay.var.clone());
    let r = arh.hi;
    let sph = Expr::add(vec![
        sq(r),
        Expr::mul(vec![Expr::int(-1), sq(&x)]),
        Expr::mul(vec![Expr::int(-1), sq(&y)]),
    ]);
    if !is_sqrt_of(az.hi, &sph) {
        return false;
    }
    // Octant ball
    let cap_ball = Expr::add(vec![sq(r), Expr::mul(vec![Expr::int(-1), sq(&x)])]);
    if az.lo == &Expr::int(0)
        && trig_equiv::equivalent(ax.hi, r)
        && is_sqrt_of(ay.hi, &cap_ball)
        && trig_equiv::equivalent(aph.hi, &pi_frac(1, 2))
    {
        return true;
    }
    // Octant ice-cream cone
    let r_over_s2 = Expr::mul(vec![
        r.clone(),
        Expr::pow(
            Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]),
            Expr::int(-1),
        ),
    ]);
    let half_cap = Expr::add(vec![
        Expr::mul(vec![Expr::rat(1, 2), sq(r)]),
        Expr::mul(vec![Expr::int(-1), sq(&x)]),
    ]);
    let cone = Expr::add(vec![sq(&x), sq(&y)]);
    trig_equiv::equivalent(ax.hi, &r_over_s2)
        && is_sqrt_of(ay.hi, &half_cap)
        && is_sqrt_of(az.lo, &cone)
        && trig_equiv::equivalent(aph.hi, &pi_frac(1, 4))
}

fn equiv_with_trig(a: &Expr, b: &Expr, dom: &Domain) -> bool {
    let sa = trig_pythagorean_fold(a, dom);
    let sb = trig_pythagorean_fold(b, dom);
    trig_equiv::equivalent(&sa, &sb) || calc_deriv_equiv::equivalent_in_domain(&sa, &sb, dom)
}

/// Exact trigonometric reduction `r^2 cos^2(t) + r^2 sin^2(t) -> r^2` and positive-base square-root folding.
fn trig_pythagorean_fold(expr: &Expr, dom: &Domain) -> Expr {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let inner = trig_pythagorean_fold(&args[0], dom);
            if let Expr::Pow(base, exp) = &inner
                && exact_eval::constant_rational(exp) == Some(crate::num::Rat::from_i64(2))
                && pos_in_domain(base, dom)
            {
                return base.as_ref().clone();
            }
            Expr::func(FuncKind::Sqrt, vec![inner])
        }
        Expr::Add(xs) => {
            let mapped: Vec<Expr> = xs.iter().map(|x| trig_pythagorean_fold(x, dom)).collect();
            if mapped.len() == 2
                && let Some(r2) = pair_cos2_sin2(&mapped[0], &mapped[1])
            {
                return r2;
            }
            Expr::add(mapped)
        }
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| trig_pythagorean_fold(x, dom)).collect()),
        Expr::Pow(b, e) => {
            let b = trig_pythagorean_fold(b, dom);
            let e = trig_pythagorean_fold(e, dom);
            if let Expr::Pow(inner, inner_e) = &b
                && exact_eval::constant_rational(inner_e) == Some(crate::num::Rat::from_i64(2))
                && let Some(r) = exact_eval::constant_rational(&e)
                && r.denom() == crate::num::Int::from_i64(2)
                && pos_in_domain(inner, dom)
            {
                return Expr::pow(inner.as_ref().clone(), Expr::Int(r.numer()));
            }
            Expr::pow(b, e)
        }
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|x| trig_pythagorean_fold(x, dom)).collect(),
        ),
        other => other.clone(),
    }
}

fn pair_cos2_sin2(a: &Expr, b: &Expr) -> Option<Expr> {
    let extract = |e: &Expr| -> Option<(Expr, FuncKind, Expr)> {
        let Expr::Pow(base, exp) = e else { return None };
        if exact_eval::constant_rational(exp) != Some(crate::num::Rat::from_i64(2)) {
            return None;
        }
        let Expr::Mul(xs) = base.as_ref() else {
            return None;
        };
        let [p, q] = xs.as_slice() else { return None };
        match (p, q) {
            (r, Expr::Func(k @ (FuncKind::Cos | FuncKind::Sin), args))
            | (Expr::Func(k @ (FuncKind::Cos | FuncKind::Sin), args), r)
                if args.len() == 1 =>
            {
                Some((sq(r), *k, args[0].clone()))
            }
            _ => None,
        }
    };
    let (r1, k1, t1) = extract(a)?;
    let (r2, k2, t2) = extract(b)?;
    (r1 == r2 && t1 == t2 && k1 != k2).then_some(r1)
}
