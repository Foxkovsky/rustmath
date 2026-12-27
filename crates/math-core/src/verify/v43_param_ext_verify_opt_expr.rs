//! Independent verifier for Family D2 (bare opt): bare parametric
//! `opt_min`/`opt_max`/`tuple_expr` case splits and monotone rational opt.
#![forbid(unsafe_code)]

use crate::ast::{Confidence, Expr, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::{
    decode_param_constraints, expr_equiv_ext, region_witnesses_tcb,
};
use super::v43_param_ext_verify_opt::v_parse_compact_binder;
use super::v43_param_ext_verify_util::{v_certified_roots, v_func_args, v_rat_expr, v_subst};
use crate::poly::bivariate::BiPoly;
use crate::poly::parameter::{add_cut, discriminant};

pub(super) fn is_bare_opt_or_tuple(expr: &Expr) -> bool {
    if let Some([a, b]) = v_func_args(expr, "tuple_expr", 2) {
        return is_bare_opt(a) && is_bare_opt(b);
    }
    is_bare_opt(expr)
}

fn is_bare_opt(expr: &Expr) -> bool {
    v_func_args(expr, "opt_min", 2).is_some() || v_func_args(expr, "opt_max", 2).is_some()
}

pub(super) fn verify_bare_opt_expr(
    ctx: &VerificationContext<'_>,
    claimed: &Expr,
) -> Option<Result<Confidence, VerifyFailure>> {
    if let Some(exp) = v_monotone_rat_expected(ctx.original_problem) {
        return Some(if expr_equiv_ext(claimed, &exp) {
            Ok(Confidence::Proved)
        } else {
            Err(VerifyFailure::NonZeroResidual)
        });
    }
    let (items, claimed_items): (Vec<&Expr>, Vec<&Expr>) =
        if let Some([e1, e2]) = v_func_args(ctx.original_problem, "tuple_expr", 2) {
            let [c1, c2] = v_func_args(claimed, "tuple_expr", 2)? else {
                return Some(Err(VerifyFailure::NonZeroResidual));
            };
            (vec![e1, e2], vec![c1, c2])
        } else {
            (vec![ctx.original_problem], vec![claimed])
        };
    let mut param = None;
    let mut tests = Vec::new();
    let mut cuts = Vec::new();
    for (&item, &claim) in items.iter().zip(&claimed_items) {
        let (is_min, args) = match (
            v_func_args(item, "opt_min", 2),
            v_func_args(item, "opt_max", 2),
        ) {
            (Some(a), None) => (true, a),
            (None, Some(a)) => (false, a),
            _ => return None,
        };
        let (x, lo, hi, p) = v_parse_compact_binder(&args[0], &args[1], &Expr::int(0), None)?;
        if param.as_ref().is_some_and(|other| other != &p) {
            return None;
        }
        let mp = MultiPoly::from_expr(&args[1]).ok()??;
        let f = BiPoly::<4>::from_multi(&mp, &x, &p)?;
        let value = UniPoly::from_expr(claim, &p).ok()??;
        let q = BiPoly::from_param(value);
        let residual = if is_min {
            f.checked_sub(&q)?
        } else {
            q.checked_sub(&f)?
        };
        let test = RangeTest::new(residual, lo, hi)?;
        test.cuts(&mut cuts);
        tests.push(test);
        param = Some(p);
    }
    let pc = decode_param_constraints(ctx.active_domain, &param?)?;
    let mut points = Vec::new();
    for cut in cuts {
        points.extend(v_certified_roots(&cut)?);
    }
    let wits = region_witnesses_tcb(&pc, &points)?;
    for (pt, _) in &wits {
        for test in &tests {
            if !test.holds(pt)? {
                return Some(Err(VerifyFailure::NonZeroResidual));
            }
        }
    }
    Some(Ok(Confidence::Proved))
}

/// Prove min(F)=0 on [l,h], with F=f-claim for a minimum and F=claim-f
/// for a maximum. Every sign read by holds() contributes its own cuts.
/// A polynomial identity cannot be inferred just from the old samples.
struct RangeTest {
    width: UniPoly,
    endpoints: [UniPoly; 2],
    origin: Option<[UniPoly; 3]>,
    interior: Interior,
}

/// The value n/d at a stationary point. Eligibility is determined by the
/// signs of a linear function at the ends of the interval (in x or x²).
struct Interior {
    n: UniPoly,
    d: UniPoly,
    sides: [UniPoly; 2],
    at_zero: Option<UniPoly>,
}

impl RangeTest {
    fn new(f: BiPoly<4>, lo: UniPoly, hi: UniPoly) -> Option<Self> {
        let width = hi.checked_sub(&lo).ok()?;
        let endpoints = [f.eval_at_x_poly(&lo)?, f.eval_at_x_poly(&hi)?];
        let deg = f.deg_x().unwrap_or(0);
        let origin = (deg >= 3).then(|| [lo.clone(), hi.clone(), f.coeff(0)]);
        let interior = match deg {
            0..=2 => Interior::quadratic([f.coeff(0), f.coeff(1), f.coeff(2)], lo, hi, false)?,
            4 => Interior::quadratic(
                f.quadratic_in_square()?,
                lo.checked_mul(&lo).ok()?,
                hi.checked_mul(&hi).ok()?,
                true,
            )?,
            3 if f.coeff(1).is_zero() && f.coeff(3).degree() == Some(0) => {
                // F'(x)=x(3A x+2B). x=0 is handled by origin.
                let a = f.coeff(3).coeff(0);
                let scale = Rat::from_i64(-2)
                    .checked_div(&Rat::from_i64(3).checked_mul(&a).ok()?)
                    .ok()?;
                let x = f.coeff(2).checked_scale(&scale).ok()?;
                Interior {
                    n: f.eval_at_x_poly(&x)?,
                    d: UniPoly::one(),
                    sides: [lo.checked_sub(&x).ok()?, hi.checked_sub(&x).ok()?],
                    at_zero: None,
                }
            }
            _ => return None,
        };
        Some(Self {
            width,
            endpoints,
            origin,
            interior,
        })
    }

    fn cuts(&self, out: &mut Vec<UniPoly>) {
        let i = &self.interior;
        for p in [&self.width, &i.n, &i.d]
            .into_iter()
            .chain(&self.endpoints)
            .chain(self.origin.iter().flatten())
            .chain(&i.sides)
            .chain(&i.at_zero)
        {
            add_cut(out, p.clone());
        }
    }

    fn holds(&self, pt: &QuadSurd) -> Option<bool> {
        use core::cmp::Ordering::*;
        let sign = |p: &UniPoly| p.eval_surd(pt).ok()?.sign_real().ok();
        if sign(&self.width)? == Less {
            return Some(false);
        }
        let mut least = sign(&self.endpoints[0])?.min(sign(&self.endpoints[1])?);
        let i = &self.interior;
        let (s, t) = (sign(&i.sides[0])?, sign(&i.sides[1])?);
        let (mut low, mut high) = (s.min(t), s.max(t));
        if let Some([l, h, v]) = &self.origin
            && sign(l)? != Greater
            && sign(h)? != Less
        {
            least = least.min(sign(v)?);
            // The image of [l,h] under x² includes zero iff l<=0<=h.
            if let Some(b) = &i.at_zero {
                let b = sign(b)?;
                low = low.min(b);
                high = high.max(b);
            }
        }
        if low != Greater && high != Less {
            let at_stationary = match sign(&i.d)? {
                Equal => return Some(least == Equal), // Degree dropped to at most one.
                Greater => sign(&i.n)?,
                Less => sign(&i.n)?.reverse(),
            };
            least = least.min(at_stationary);
        }
        Some(least == Equal)
    }
}

impl Interior {
    fn quadratic([c, b, a]: [UniPoly; 3], l: UniPoly, h: UniPoly, squared: bool) -> Option<Self> {
        let slope = |t: &UniPoly| {
            a.checked_mul(t)
                .ok()?
                .checked_scale(&Rat::from_i64(2))
                .ok()?
                .checked_add(&b)
                .ok()
        };
        // F(-B/(2A))=(B²-4AC)/(-4A). The slope straddles zero
        // exactly when the stationary point is in the image interval.
        Some(Self {
            n: discriminant(&c, &b, &a)?,
            d: a.checked_scale(&Rat::from_i64(-4)).ok()?,
            sides: [slope(&l)?, slope(&h)?],
            at_zero: squared.then_some(b),
        })
    }
}

fn v_monotone_rat_expected(input: &Expr) -> Option<Expr> {
    let (is_min, args) = match (
        v_func_args(input, "opt_min", 2),
        v_func_args(input, "opt_max", 2),
    ) {
        (Some(a), None) => (true, a),
        (None, Some(a)) => (false, a),
        _ => return None,
    };
    let (var, lo, hi, param) = v_parse_compact_binder(&args[0], &args[1], &Expr::int(0), None)?;
    if lo.degree().unwrap_or(0) > 0 || hi.degree().unwrap_or(0) > 0 {
        return None;
    }
    let (lr, hr) = (lo.coeff(0), hi.coeff(0));
    if lr >= hr {
        return None;
    }
    let terms = match &args[1] {
        Expr::Add(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut dir: Option<i8> = None;
    for t in terms {
        let (num, den) = extract_multivar_rational(t).ok()??;
        if num.degree_in(&var) != 0 || den.degree_in(&var) != 1 {
            return None;
        }
        let du = UniPoly::from_expr(&den.to_expr(), &var).ok()??;
        let sl = du.coeff(1);
        let pole = du.coeff(0).neg_val().checked_div(&sl).ok()?;
        if pole >= lr && pole <= hr {
            return None;
        }
        let nu = UniPoly::from_expr(&num.to_expr(), &param).ok()??;
        let ns = if nu.degree() == Some(0) {
            if nu.coeff(0).is_positive() { 1 } else { -1 }
        } else if nu.degree() == Some(2) && nu.coeff(1).is_zero() && nu.coeff(0).is_zero() {
            if nu.coeff(2).is_positive() { 1 } else { -1 }
        } else {
            return None;
        };
        let d = if (ns > 0) ^ sl.is_positive() { 1 } else { -1 };
        if dir.is_some_and(|prev| prev != d) {
            return None;
        }
        dir = Some(d);
    }
    let pick = if (dir? < 0) == is_min { hr } else { lr };
    Some(v_subst(&args[1], &var, &v_rat_expr(&pick)))
}

#[cfg(test)]
#[allow(clippy::expect_used)]
mod tests {
    use super::*;
    use crate::{SymbolId, parse_protocol, to_expr};

    fn test(formula: &str, lo: i64, hi: i64) -> RangeTest {
        let expr = to_expr(&parse_protocol(formula).expect("protocol")).expect("expression");
        let p = MultiPoly::from_expr(&expr)
            .expect("budget")
            .expect("polynomial");
        let f = BiPoly::from_multi(&p, &SymbolId::new("x"), &SymbolId::new("a")).expect("degree");
        let bound = |n| UniPoly::constant(Rat::from_i64(n));
        RangeTest::new(f, bound(lo), bound(hi)).expect("range certificate")
    }

    #[test]
    fn extrema_include_degree_drops_and_turning_points_on_either_side_of_zero() {
        let quadratic = test("{a*x^2}", -1, 1);
        let even = test("{(x^2-a)^2}", -1, 1);
        let cubic = test("{(x-2*a)^2*(x+a)}", 0, 1);
        for k in -8..=8 {
            let a = QuadSurd::from_rat(
                &Rat::from_i64(k)
                    .checked_div(&Rat::from_i64(4))
                    .expect("quarter"),
            );
            assert_eq!(quadratic.holds(&a), Some(k >= 0));
            assert_eq!(even.holds(&a), Some((0..=4).contains(&k)));
            assert_eq!(cubic.holds(&a), Some((0..=2).contains(&k)));
        }
    }

    #[test]
    fn square_image_contains_the_stationary_point_only_on_the_longer_side() {
        let a = QuadSurd::from_rat(&Rat::from_i64(0));
        // (x²-1)(x²-4) reaches -9/4 at -sqrt(5/2).
        let best = "{4*(x^2-1)*(x^2-4)+9}";
        assert_eq!(test(best, -2, 1).holds(&a), Some(true));
        assert_eq!(test(best, -1, 1).holds(&a), Some(false));
        assert_eq!(test("{(x^2-1)*(x^2-4)}", -2, 1).holds(&a), Some(false));
        assert_eq!(test("{x^2}", 1, -1).holds(&a), Some(false));
        assert_eq!(test("{(x-2)^2}", 2, 2).holds(&a), Some(true));
    }
}
