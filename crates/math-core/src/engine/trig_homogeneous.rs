//! Generalized homogeneous and rational-tangent trigonometric equations in `u = k*x`.
//!
//! Reduces quadrant-shifted angles (`f(q*pi/2 ± m*u)`), expands double angles
//! (`sin(2u) = 2sc`, `cos(2u) = c^2 - s^2`), clears `tan/cot/sec/csc` denominators
//! while tracking excluded poles, homogenizes same-parity terms with `s^2 + c^2 = 1`,
//! and solves the resulting degree `1..=4` polynomial in `t = tan(u)`.
#![forbid(unsafe_code)]

use super::trig_hom_proj::{
    Poles, RatSC, base_frequency, c_poly, const_rat, mark_poly_pole, neg_poly, parse_angle, s_poly,
    sin_cos_for,
};
use super::{ineq_roots, kernels, m3_trig_eq, m3_trig_steps};
use crate::ast::{Expr, FuncKind, MathConst, Obligation, RelOp, StepKind, SymbolId};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::{multivar::MultiPoly, unipoly::UniPoly};
use std::collections::BTreeMap;

fn trig_atom_sc(
    kind: FuncKind,
    arg: &Expr,
    x: &SymbolId,
    freq: &Rat,
    poles: &mut Poles,
) -> Option<RatSC> {
    let (slope, q) = parse_angle(arg, x)?;
    let ratio = slope.checked_div(freq).ok()?;
    let mult = ratio
        .is_integer()
        .then(|| ratio.numer().to_i64())
        .flatten()?;
    let (sin_e, cos_e) = sin_cos_for(mult, q)?;
    match kind {
        FuncKind::Sin => Some(RatSC::from_poly(sin_e)),
        FuncKind::Cos => Some(RatSC::from_poly(cos_e)),
        FuncKind::Tan => {
            mark_poly_pole(&cos_e, poles)?;
            Some(RatSC {
                num: sin_e,
                den: cos_e,
            })
        }
        FuncKind::Cot => {
            mark_poly_pole(&sin_e, poles)?;
            Some(RatSC {
                num: cos_e,
                den: sin_e,
            })
        }
        FuncKind::Sec => {
            mark_poly_pole(&cos_e, poles)?;
            Some(RatSC {
                num: MultiPoly::one(),
                den: cos_e,
            })
        }
        FuncKind::Csc => {
            mark_poly_pole(&sin_e, poles)?;
            Some(RatSC {
                num: MultiPoly::one(),
                den: sin_e,
            })
        }
        _ => None,
    }
}

fn to_rat_sc(e: &Expr, x: &SymbolId, freq: &Rat, poles: &mut Poles) -> Option<RatSC> {
    if let Some(r) = const_rat(e) {
        return Some(RatSC::from_poly(MultiPoly::constant(r)));
    }
    match e {
        Expr::Func(kind, args) if args.len() == 1 => trig_atom_sc(*kind, &args[0], x, freq, poles),
        Expr::Add(v) if !v.is_empty() => {
            let mut acc = to_rat_sc(&v[0], x, freq, poles)?;
            for item in &v[1..] {
                acc = acc.add(&to_rat_sc(item, x, freq, poles)?)?;
            }
            Some(acc)
        }
        Expr::Mul(v) if !v.is_empty() => {
            let mut acc = RatSC::from_poly(MultiPoly::one());
            for item in v {
                acc = acc.mul(&to_rat_sc(item, x, freq, poles)?)?;
            }
            Some(acc)
        }
        Expr::Pow(b, k) => {
            let Expr::Int(n) = k.as_ref() else {
                return None;
            };
            let p = n.to_i64()?;
            if !(-4..=4).contains(&p) || p == 0 {
                return None;
            }
            let mut base = to_rat_sc(b, x, freq, poles)?;
            if p < 0 {
                if base.num.is_zero() {
                    return None;
                }
                mark_poly_pole(&base.num, poles)?;
                base = RatSC {
                    num: base.den,
                    den: base.num,
                };
            }
            let mut acc = base.clone();
            for _ in 1..p.unsigned_abs() {
                acc = acc.mul(&base)?;
            }
            Some(acc)
        }
        _ => None,
    }
}

fn project_equation(problem: &Expr, x: &SymbolId) -> Option<(Rat, UniPoly, bool, Poles)> {
    if problem.node_count() > 160 || problem.depth() > 18 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, a, b) = problem else {
        return None;
    };
    let freq = base_frequency(problem, x)?;
    let mut poles = Poles::default();
    let la = to_rat_sc(a, x, &freq, &mut poles)?;
    let rb = to_rat_sc(b, x, &freq, &mut poles)?;
    let diff_rat = la.add(&RatSC {
        num: neg_poly(&rb.num)?,
        den: rb.den,
    })?;
    let diff = diff_rat.num;
    if diff.is_zero() {
        return None;
    }
    let max_deg = diff.terms().keys().map(|m| m.values().sum::<u32>()).max()?;
    if !(1..=4).contains(&max_deg) {
        return None;
    }
    let s2_c2 = s_poly()
        .checked_mul(&s_poly())
        .ok()?
        .checked_add(&c_poly().checked_mul(&c_poly()).ok()?)
        .ok()?;
    let mut hom = MultiPoly::zero();
    for (mon, coeff) in diff.terms() {
        let d: u32 = mon.values().sum();
        if !(max_deg - d).is_multiple_of(2) {
            return None;
        }
        let mut term =
            MultiPoly::from_terms(BTreeMap::from([(mon.clone(), coeff.clone())])).ok()?;
        for _ in 0..(max_deg - d) / 2 {
            term = term.checked_mul(&s2_c2).ok()?;
        }
        hom = hom.checked_add(&term).ok()?;
    }
    let mut coeffs = vec![Rat::zero(); max_deg as usize + 1];
    for (mon, coeff) in hom.terms() {
        let s_deg = *mon.get(&SymbolId::new("s")).unwrap_or(&0) as usize;
        coeffs[s_deg] = coeffs[s_deg].checked_add(coeff).ok()?;
    }
    let poly = UniPoly::from_coeffs(coeffs).ok()?;
    let pole_inf = poly.degree().is_none_or(|d| d < max_deg as usize) && !poles.cos;
    Some((freq, poly, pole_inf, poles))
}

fn angle_expr(freq: &Rat, x: &SymbolId) -> Expr {
    let sym = Expr::Symbol(x.clone());
    if freq.is_one() {
        sym
    } else {
        canon(&Expr::mul(vec![rat_to_expr(freq), sym]))
            .unwrap_or_else(|_| Expr::mul(vec![rat_to_expr(freq), Expr::Symbol(x.clone())]))
    }
}

fn scaled_expr(base: Expr, freq: &Rat) -> Option<Expr> {
    if freq.is_one() {
        return canon(&base).ok();
    }
    let inv = freq.checked_recip().ok()?;
    canon(&Expr::mul(vec![rat_to_expr(&inv), base])).ok()
}

type TrigFamilies = (Vec<Expr>, Vec<(Expr, Expr)>);

fn build_factors_and_families(
    roots: Vec<QuadSurd>,
    pole: bool,
    freq: &Rat,
    x: &SymbolId,
) -> Option<TrigFamilies> {
    let u = angle_expr(freq, x);
    let cos = Expr::func(FuncKind::Cos, vec![u.clone()]);
    let sin = Expr::func(FuncKind::Sin, vec![u]);
    let pi = Expr::Const(MathConst::Pi);
    let period = scaled_expr(pi.clone(), freq)?;
    let mut factors = vec![];
    let mut families = vec![];
    if pole {
        factors.push(cos.clone());
        families.push((
            scaled_expr(Expr::mul(vec![Expr::rat(1, 2), pi]), freq)?,
            period.clone(),
        ));
    }
    for root in roots {
        let arg = root.to_expr();
        let base = if root.is_zero() {
            Expr::int(0)
        } else {
            scaled_expr(Expr::func(FuncKind::Atan, vec![arg.clone()]), freq)?
        };
        let factor = if root.is_zero() {
            sin.clone()
        } else {
            Expr::add(vec![
                sin.clone(),
                Expr::mul(vec![Expr::int(-1), arg, cos.clone()]),
            ])
        };
        families.push((base, period.clone()));
        factors.push(factor);
    }
    Some((factors, families))
}

pub(super) fn solve(problem: &Expr, x: &SymbolId) -> Option<kernels::KernelOutcome> {
    let (freq, p, pole, poles) = project_equation(problem, x)?;
    let raw_roots = ineq_roots::roots_of(&p).ok()?;
    let one = QuadSurd::from_rat(&Rat::one());
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let roots: Vec<QuadSurd> = raw_roots
        .into_iter()
        .filter(|r| !(poles.sin && r.is_zero()) && !(poles.pm1 && (r == &one || r == &neg_one)))
        .collect();
    if roots.is_empty() && !pole {
        return None;
    }
    let (mut factors, families) = build_factors_and_families(roots, pole, &freq, x)?;
    let lhs = if factors.len() <= 1 {
        factors.pop()?
    } else {
        Expr::mul(factors)
    };
    let reduced = Expr::rel(RelOp::Eq, lhs, Expr::int(0));
    if crate::verify::is_no_op(problem, &reduced) {
        return None;
    }
    let answer = m3_trig_eq::periodic_answer(problem, x, &families);
    let mut out = kernels::outcome(
        reduced.clone(),
        Obligation::TrigEquationProof,
        Some(answer),
        vec![],
    );
    out.guards = m3_trig_eq::trig_domain_guards(problem);
    out.step.kind = StepKind::Transform;
    out.step.rule = Some("kernel_zero_product_split");
    out.extra_steps.push((
        Some("trig_eq_basic"),
        m3_trig_steps::final_step(&reduced, Obligation::TrigEquationProof),
    ));
    Some(out)
}
