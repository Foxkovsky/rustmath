//! Polar, cylindrical, and spherical coordinate transforms for 2D/3D iterated integrals.
#![forbid(unsafe_code)]

use crate::ast::{
    CalcKind, CalcLine, Confidence, Constraint, Expr, FuncKind, MathConst, Obligation, StepDetail,
    StepKind, SymbolId,
};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::poly::multivar::MultiPoly;

use super::super::{Axis, split};
use crate::engine::kernels::KernelStep;

/// Result of a recognized coordinate transform: the transform step plus extra domain guards.
pub(super) struct CoordTransform {
    pub(super) step: KernelStep,
    pub(super) guards: Vec<Constraint>,
}

/// Attempts a 2D polar, 3D spherical, or 3D cylindrical coordinate change.
pub(super) fn transform(input: &Expr) -> Option<CoordTransform> {
    if let Some(t) = polar_2d(input) {
        return Some(t);
    }
    if let Some(t) = spherical_3d(input) {
        return Some(t);
    }
    cylindrical_3d(input)
}

fn sq(x: &Expr) -> Expr {
    Expr::pow(x.clone(), Expr::int(2))
}

fn pi_mul(n: i64, d: i64) -> Expr {
    canon(&Expr::mul(vec![
        Expr::rat(n, d),
        Expr::Const(MathConst::Pi),
    ]))
    .unwrap_or_else(|_| Expr::mul(vec![Expr::rat(n, d), Expr::Const(MathConst::Pi)]))
}

fn calc_eq(lhs: Expr, rhs: Expr) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: None,
        var: None,
        formula: None,
        chain: vec![lhs, rhs],
        confidence: Confidence::Proved,
    }
}

fn is_pos_radius(expr: &Expr) -> Option<Vec<Constraint>> {
    if let Expr::Symbol(_) = expr {
        return Some(vec![Constraint::Positive(expr.clone())]);
    }
    let val = crate::engine::area::approximate(expr)?;
    (val > 0.0 && val.is_finite()).then(Vec::new)
}

fn same_poly(a: &Expr, b: &Expr) -> bool {
    let ca = canon(a).unwrap_or_else(|_| a.clone());
    let cb = canon(b).unwrap_or_else(|_| b.clone());
    match (
        MultiPoly::from_expr(&ca).ok().flatten(),
        MultiPoly::from_expr(&cb).ok().flatten(),
    ) {
        (Some(pa), Some(pb)) => pa == pb,
        _ => ca == cb,
    }
}

fn is_sqrt_of(expr: &Expr, expected_rad: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 && same_poly(&args[0], expected_rad))
}

fn is_neg_sqrt_of(expr: &Expr, expected_rad: &Expr) -> bool {
    if let Expr::Mul(xs) = expr
        && xs.len() == 2
        && xs
            .iter()
            .any(|x| as_rat(x) == Some(crate::num::Rat::from_i64(-1)))
        && xs.iter().any(|x| is_sqrt_of(x, expected_rad))
    {
        return true;
    }
    false
}

/// Substitutes `(x, y)` with `(r cos θ, r sin θ)` and simplifies `x^2 + y^2 -> r^2`.
fn polar_body(body: &Expr, x: &SymbolId, y: &SymbolId, r: &Expr, theta: &Expr) -> Option<Expr> {
    let x_e = Expr::Symbol(x.clone());
    let y_e = Expr::Symbol(y.clone());
    let sum_sq = Expr::add(vec![sq(&x_e), sq(&y_e)]);
    if same_poly(body, &sum_sq) {
        return Some(sq(r));
    }
    if is_sqrt_of(body, &sum_sq) {
        return Some(r.clone());
    }
    if let Expr::Pow(base, exp) = body
        && same_poly(base, &sum_sq)
        && let Some(p) = as_rat(exp)
    {
        let doubled = p.checked_mul(&crate::num::Rat::from_i64(2)).ok()?;
        if doubled.is_integer() {
            return Some(Expr::pow(r.clone(), Expr::Int(doubled.numer())));
        }
    }
    if body == &x_e {
        return Some(Expr::mul(vec![
            r.clone(),
            Expr::func(FuncKind::Cos, vec![theta.clone()]),
        ]));
    }
    if body == &y_e {
        return Some(Expr::mul(vec![
            r.clone(),
            Expr::func(FuncKind::Sin, vec![theta.clone()]),
        ]));
    }
    if body == &Expr::int(1) {
        return Some(Expr::int(1));
    }
    // General polynomial like `2*x*y`
    let mp = MultiPoly::from_expr(body).ok()??;
    if mp.terms().len() == 1
        && let Some((mono, c)) = mp.terms().iter().next()
        && mono.keys().all(|k| k == x || k == y)
    {
        let px = mono.get(x).copied().unwrap_or(0);
        let py = mono.get(y).copied().unwrap_or(0);
        let mut factors = vec![crate::canon::eval::rat_to_expr(c)];
        if px + py > 0 {
            factors.push(Expr::pow(r.clone(), Expr::int(i64::from(px + py))));
        }
        if px > 0 {
            factors.push(Expr::pow(
                Expr::func(FuncKind::Cos, vec![theta.clone()]),
                Expr::int(i64::from(px)),
            ));
        }
        if py > 0 {
            factors.push(Expr::pow(
                Expr::func(FuncKind::Sin, vec![theta.clone()]),
                Expr::int(i64::from(py)),
            ));
        }
        return canon(&Expr::mul(factors)).ok();
    }
    None
}

fn polar_2d(input: &Expr) -> Option<CoordTransform> {
    let (ax, inside) = split(input)?;
    let (ay, body) = split(inside)?;
    if matches!(body, Expr::Integral { .. }) {
        return None;
    }
    let x = Expr::Symbol(ax.var.clone());
    let r_sym = SymbolId::new("r");
    let th_sym = SymbolId::new("θ");
    let r = Expr::Symbol(r_sym.clone());
    let th = Expr::Symbol(th_sym.clone());
    let (th_lo, th_hi, r_hi, guards) = match_polar_region(&ax, &ay, &x, &th)?;
    let mapped = polar_body(body, ax.var, ay.var, &r, &th)?;
    let integrand = canon(&Expr::mul(vec![mapped, r.clone()])).ok()?;
    let inner = Expr::integral(integrand, Some(r_sym), Some((Expr::int(0), r_hi)));
    let after = Expr::integral(inner, Some(th_sym), Some((th_lo, th_hi)));
    Some(CoordTransform {
        step: build_polar_step(after, &r, &th),
        guards,
    })
}

fn match_polar_region(
    ax: &Axis<'_>,
    ay: &Axis<'_>,
    x: &Expr,
    th: &Expr,
) -> Option<(Expr, Expr, Expr, Vec<Constraint>)> {
    if ax.lo != &Expr::int(0) {
        return None;
    }
    // 1. Quarter disk: x in [0, R], y in [0, sqrt(R^2 - x^2)]
    let cap = Expr::add(vec![sq(ax.hi), Expr::mul(vec![Expr::int(-1), sq(x)])]);
    if ay.lo == &Expr::int(0) && is_sqrt_of(ay.hi, &cap) {
        let guards = is_pos_radius(ax.hi)?;
        return Some((Expr::int(0), pi_mul(1, 2), ax.hi.clone(), guards));
    }
    // 2. Sector [π/3, π/2]: x in [0, R/2], y in [sqrt(3)*x, sqrt(R^2 - x^2)]
    if let Some(r_val) = as_rat(ax.hi).filter(|v| v.is_positive()) {
        let radius = crate::canon::eval::rat_to_expr(
            &r_val.checked_mul(&crate::num::Rat::from_i64(2)).ok()?,
        );
        let rad = Expr::add(vec![sq(&radius), Expr::mul(vec![Expr::int(-1), sq(x)])]);
        let sqrt3_x = Expr::mul(vec![
            Expr::func(FuncKind::Sqrt, vec![Expr::int(3)]),
            x.clone(),
        ]);
        if canon(ay.lo).ok() == canon(&sqrt3_x).ok() && is_sqrt_of(ay.hi, &rad) {
            return Some((pi_mul(1, 3), pi_mul(1, 2), radius, Vec::new()));
        }
    }
    // 3. Offset circle: x in [0, 2R], y in [0, sqrt(2Rx - x^2)] => θ in [0, π/2], r in [0, 2R cos θ]
    let offset_cap = Expr::add(vec![
        Expr::mul(vec![ax.hi.clone(), x.clone()]),
        Expr::mul(vec![Expr::int(-1), sq(x)]),
    ]);
    if ay.lo == &Expr::int(0) && is_sqrt_of(ay.hi, &offset_cap) {
        let guards = is_pos_radius(ax.hi)?;
        let r_hi = canon(&Expr::mul(vec![
            ax.hi.clone(),
            Expr::func(FuncKind::Cos, vec![th.clone()]),
        ]))
        .ok()?;
        return Some((Expr::int(0), pi_mul(1, 2), r_hi, guards));
    }
    None
}

fn build_polar_step(after: Expr, r: &Expr, th: &Expr) -> KernelStep {
    let x_map = Expr::mul(vec![r.clone(), Expr::func(FuncKind::Cos, vec![th.clone()])]);
    let y_map = Expr::mul(vec![r.clone(), Expr::func(FuncKind::Sin, vec![th.clone()])]);
    let radius = Expr::add(vec![sq(&x_map), sq(&y_map)]);
    KernelStep {
        after,
        rule: Some("integrate_substitution"),
        obligation: Obligation::IntegralStep { subst: None },
        args: vec![x_map, y_map, r.clone()],
        kind: StepKind::Transform,
        detail: Some(StepDetail::Calculations(vec![calc_eq(radius, sq(r))])),
        substeps: Vec::new(),
    }
}

fn cylindrical_3d(input: &Expr) -> Option<CoordTransform> {
    let (ax, s1) = split(input)?;
    let (ay, s2) = split(s1)?;
    let (az, body) = split(s2)?;
    if matches!(body, Expr::Integral { .. }) {
        return None;
    }
    let x = Expr::Symbol(ax.var.clone());
    let y = Expr::Symbol(ay.var.clone());
    let r_sym = SymbolId::new("r");
    let th_sym = SymbolId::new("θ");
    let r = Expr::Symbol(r_sym.clone());
    let th = Expr::Symbol(th_sym.clone());
    let radius = ax.hi;
    let neg_rad = canon(&Expr::mul(vec![Expr::int(-1), radius.clone()])).ok()?;
    let cap = Expr::add(vec![sq(radius), Expr::mul(vec![Expr::int(-1), sq(&x)])]);
    let (th_hi, mut guards) = if canon(ax.lo).ok() == Some(neg_rad)
        && is_neg_sqrt_of(ay.lo, &cap)
        && is_sqrt_of(ay.hi, &cap)
    {
        (pi_mul(2, 1), is_pos_radius(radius)?)
    } else if ax.lo == &Expr::int(0) && ay.lo == &Expr::int(0) && is_sqrt_of(ay.hi, &cap) {
        (pi_mul(1, 2), is_pos_radius(radius)?)
    } else {
        return None;
    };
    let z_lo = replace_r2(az.lo, &x, &y, &r)?;
    let z_hi = replace_r2(az.hi, &x, &y, &r)?;
    for sym in z_hi.free_symbols().union(&z_lo.free_symbols()) {
        if sym != &r_sym && !radius.free_symbols().contains(sym) {
            guards.push(Constraint::Positive(Expr::Symbol(sym.clone())));
        }
    }
    let mapped_body = replace_r2(body, &x, &y, &r)?;
    if !radius.free_symbols().is_empty() && has_radical_of(&mapped_body, az.var) {
        return None;
    }
    let integrand = canon(&Expr::mul(vec![mapped_body, r.clone()])).ok()?;
    let iz = Expr::integral(integrand, Some(az.var.clone()), Some((z_lo, z_hi)));
    let ir = Expr::integral(iz, Some(r_sym), Some((Expr::int(0), radius.clone())));
    let after = Expr::integral(ir, Some(th_sym), Some((Expr::int(0), th_hi)));
    Some(CoordTransform {
        step: build_polar_step(after, &r, &th),
        guards,
    })
}

fn replace_r2(expr: &Expr, x: &Expr, y: &Expr, r: &Expr) -> Option<Expr> {
    let sum_sq = Expr::add(vec![sq(x), sq(y)]);
    if same_poly(expr, &sum_sq) {
        return Some(sq(r));
    }
    if is_sqrt_of(expr, &sum_sq) {
        return Some(r.clone());
    }
    if !expr
        .free_symbols()
        .iter()
        .any(|s| Expr::Symbol(s.clone()) == *x || Expr::Symbol(s.clone()) == *y)
    {
        return Some(expr.clone());
    }
    match expr {
        Expr::Add(xs) => {
            // Check e.g. R^2 - x^2 - y^2 = R^2 - r^2
            let with_r2 = Expr::add(vec![expr.clone(), sum_sq.clone()]);
            if !with_r2.free_symbols().iter().any(|s| {
                let se = Expr::Symbol(s.clone());
                se == *x || se == *y
            }) || MultiPoly::from_expr(&with_r2)
                .ok()
                .flatten()
                .is_some_and(|p| {
                    let syms = p.to_expr().free_symbols();
                    !syms
                        .iter()
                        .any(|s| Expr::Symbol(s.clone()) == *x || Expr::Symbol(s.clone()) == *y)
                })
            {
                let rest = MultiPoly::from_expr(&with_r2).ok()??.to_expr();
                return canon(&Expr::add(vec![
                    rest,
                    Expr::mul(vec![Expr::int(-1), sq(r)]),
                ]))
                .ok();
            }
            let mapped = xs
                .iter()
                .map(|i| replace_r2(i, x, y, r))
                .collect::<Option<Vec<_>>>()?;
            canon(&Expr::add(mapped)).ok()
        }
        Expr::Mul(xs) => {
            let mapped = xs
                .iter()
                .map(|i| replace_r2(i, x, y, r))
                .collect::<Option<Vec<_>>>()?;
            canon(&Expr::mul(mapped)).ok()
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(Expr::func(
            FuncKind::Sqrt,
            vec![replace_r2(&args[0], x, y, r)?],
        )),
        _ => None,
    }
}

fn spherical_3d(input: &Expr) -> Option<CoordTransform> {
    let (ax, s1) = split(input)?;
    let (ay, s2) = split(s1)?;
    let (az, body) = split(s2)?;
    if matches!(body, Expr::Integral { .. }) || ax.lo != &Expr::int(0) || ay.lo != &Expr::int(0) {
        return None;
    }
    let x = Expr::Symbol(ax.var.clone());
    let y = Expr::Symbol(ay.var.clone());
    let z = Expr::Symbol(az.var.clone());
    let sum_xy = Expr::add(vec![sq(&x), sq(&y)]);
    let rho_sym = SymbolId::new("ρ");
    let phi_sym = SymbolId::new("φ");
    let th_sym = SymbolId::new("θ");
    let rho = Expr::Symbol(rho_sym.clone());
    let phi = Expr::Symbol(phi_sym.clone());
    let th = Expr::Symbol(th_sym.clone());

    // Case 1: Octant ball (x in [0, R], y in [0, sqrt(R^2-x^2)], z in [0, sqrt(R^2-x^2-y^2)])
    // Case 2: Ice-cream cone (x in [0, R/sqrt(2)], y in [0, sqrt(R^2/2-x^2)], z in [sqrt(x^2+y^2), sqrt(R^2-x^2-y^2)])
    let (radius, phi_hi) = match_spherical_region(&ax, &ay, &az, &x, &y, &sum_xy)?;
    let guards = is_pos_radius(&radius)?;
    let mapped = if body == &Expr::int(1) {
        Expr::int(1)
    } else if body == &z {
        Expr::mul(vec![
            rho.clone(),
            Expr::func(FuncKind::Cos, vec![phi.clone()]),
        ])
    } else {
        return None;
    };
    let jac = Expr::mul(vec![sq(&rho), Expr::func(FuncKind::Sin, vec![phi.clone()])]);
    let integrand = canon(&Expr::mul(vec![mapped, jac.clone()])).ok()?;
    let i_rho = Expr::integral(integrand, Some(rho_sym), Some((Expr::int(0), radius)));
    let i_phi = Expr::integral(i_rho, Some(phi_sym), Some((Expr::int(0), phi_hi)));
    let after = Expr::integral(i_phi, Some(th_sym), Some((Expr::int(0), pi_mul(1, 2))));
    let x_m = Expr::mul(vec![
        rho.clone(),
        Expr::func(FuncKind::Sin, vec![phi.clone()]),
        Expr::func(FuncKind::Cos, vec![th.clone()]),
    ]);
    let y_m = Expr::mul(vec![
        rho.clone(),
        Expr::func(FuncKind::Sin, vec![phi.clone()]),
        Expr::func(FuncKind::Sin, vec![th.clone()]),
    ]);
    let z_m = Expr::mul(vec![
        rho.clone(),
        Expr::func(FuncKind::Cos, vec![phi.clone()]),
    ]);
    let step = KernelStep {
        after,
        rule: Some("integrate_substitution"),
        obligation: Obligation::IntegralStep { subst: None },
        args: vec![x_m, y_m, z_m, jac],
        kind: StepKind::Transform,
        detail: None,
        substeps: Vec::new(),
    };
    Some(CoordTransform { step, guards })
}

fn match_spherical_region(
    ax: &Axis<'_>,
    ay: &Axis<'_>,
    az: &Axis<'_>,
    x: &Expr,
    y: &Expr,
    sum_xy: &Expr,
) -> Option<(Expr, Expr)> {
    let cap_ball = Expr::add(vec![sq(ax.hi), Expr::mul(vec![Expr::int(-1), sq(x)])]);
    let sph_ball = Expr::add(vec![
        sq(ax.hi),
        Expr::mul(vec![Expr::int(-1), sq(x)]),
        Expr::mul(vec![Expr::int(-1), sq(y)]),
    ]);
    if az.lo == &Expr::int(0) && is_sqrt_of(ay.hi, &cap_ball) && is_sqrt_of(az.hi, &sph_ball) {
        return Some((ax.hi.clone(), pi_mul(1, 2)));
    }
    // Ice-cream cone: ax.hi = R / sqrt(2) => extract R cleanly.
    let r_cand = extract_over_sqrt2(ax.hi)?;
    let half_r2 = Expr::add(vec![
        Expr::mul(vec![Expr::rat(1, 2), sq(&r_cand)]),
        Expr::mul(vec![Expr::int(-1), sq(x)]),
    ]);
    let sph_cone = Expr::add(vec![
        sq(&r_cand),
        Expr::mul(vec![Expr::int(-1), sq(x)]),
        Expr::mul(vec![Expr::int(-1), sq(y)]),
    ]);
    if is_sqrt_of(ay.hi, &half_r2) && is_sqrt_of(az.lo, sum_xy) && is_sqrt_of(az.hi, &sph_cone) {
        return Some((r_cand, pi_mul(1, 4)));
    }
    None
}

fn extract_over_sqrt2(expr: &Expr) -> Option<Expr> {
    let s2 = Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]);
    let scaled = canon(&Expr::mul(vec![expr.clone(), s2])).ok()?;
    let has_sqrt = |e: &Expr| {
        fn walk(node: &Expr) -> bool {
            matches!(node, Expr::Func(FuncKind::Sqrt, _)) || node.any_child(walk)
        }
        walk(e)
    };
    if !has_sqrt(&scaled) && scaled != Expr::int(0) {
        return Some(scaled);
    }
    None
}

fn has_radical_of(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Sqrt | FuncKind::Root, args)
            if args.iter().any(|a| a.free_symbols().contains(var)) =>
        {
            true
        }
        other => other.any_child(|c| has_radical_of(c, var)),
    }
}
