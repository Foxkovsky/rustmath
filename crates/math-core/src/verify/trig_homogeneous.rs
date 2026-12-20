//! Independent TCB verification of generalized homogeneous and rational-tangent
//! trigonometric equations in projective coordinates `(s, c) = (sin(k*x), cos(k*x))`.
#![forbid(unsafe_code)]

use super::obligations::VerificationContext;
use super::trig_hom_proj::{
    Poles, RatSC, base_frequency, c_poly, mark_poly_pole, neg_poly, parse_angle, rat_of, s_poly,
    sin_cos_for,
};
use crate::ast::{Answer, Completeness, Expr, FuncKind, RelOp, Step, StepKind, SymbolId};
use crate::canon::surd::QuadSurd as Q;
use crate::num::{Int, Rat};
use crate::poly::{multivar::MultiPoly, unipoly::UniPoly};
use std::collections::BTreeMap;

fn formal_trig_atom(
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

fn formal_sc(e: &Expr, x: &SymbolId, freq: &Rat, poles: &mut Poles) -> Option<RatSC> {
    if let Some(r) = rat_of(e) {
        return Some(RatSC::from_poly(MultiPoly::constant(r)));
    }
    match e {
        Expr::Func(kind, args) if args.len() == 1 => {
            formal_trig_atom(*kind, &args[0], x, freq, poles)
        }
        Expr::Add(v) if !v.is_empty() => {
            let mut acc = formal_sc(&v[0], x, freq, poles)?;
            for item in &v[1..] {
                acc = acc.add(&formal_sc(item, x, freq, poles)?)?;
            }
            Some(acc)
        }
        Expr::Mul(v) if !v.is_empty() => {
            let mut acc = RatSC::from_poly(MultiPoly::one());
            for item in v {
                acc = acc.mul(&formal_sc(item, x, freq, poles)?)?;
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
            let mut base = formal_sc(b, x, freq, poles)?;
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

fn project(e: &Expr, x: &SymbolId) -> Option<(Rat, Vec<Q>, bool, bool)> {
    if e.node_count() > 160 || e.depth() > 18 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, a, b) = e else {
        return None;
    };
    let freq = base_frequency(e, x)?;
    let mut poles = Poles::default();
    let (la, rb) = (
        formal_sc(a, x, &freq, &mut poles)?,
        formal_sc(b, x, &freq, &mut poles)?,
    );
    let p = la
        .add(&RatSC {
            num: neg_poly(&rb.num)?,
            den: rb.den,
        })?
        .num;
    let degree = p.terms().keys().map(|m| m.values().sum::<u32>()).max()?;
    if !(1..=4).contains(&degree) {
        return None;
    }
    let s2_c2 = s_poly()
        .checked_mul(&s_poly())
        .ok()?
        .checked_add(&c_poly().checked_mul(&c_poly()).ok()?)
        .ok()?;
    let mut hom = MultiPoly::zero();
    for (m, v) in p.terms() {
        let d: u32 = m.values().sum();
        if !(degree - d).is_multiple_of(2) {
            return None;
        }
        let mut term = MultiPoly::from_terms(BTreeMap::from([(m.clone(), v.clone())])).ok()?;
        for _ in 0..(degree - d) / 2 {
            term = term.checked_mul(&s2_c2).ok()?;
        }
        hom = hom.checked_add(&term).ok()?;
    }
    let mut coeffs = vec![Rat::zero(); degree as usize + 1];
    for (m, v) in hom.terms() {
        let i = *m.get(&SymbolId::new("s")).unwrap_or(&0) as usize;
        coeffs[i] = coeffs[i].checked_add(v).ok()?;
    }
    let polynomial = UniPoly::from_coeffs(coeffs).ok()?;
    let pole = polynomial.degree().is_none_or(|d| d < degree as usize) && !poles.cos;
    let mixed = p.terms().keys().any(|m| m.len() == 2);
    let (one, neg_one) = (Q::from_rat(&Rat::one()), Q::from_rat(&Rat::from_i64(-1)));
    let roots = super::interval_scan::roots_of(&polynomial)?
        .into_iter()
        .filter(|r| !(poles.sin && r.is_zero()) && !(poles.pm1 && (r == &one || r == &neg_one)))
        .collect();
    Some((freq, roots, pole, mixed))
}

/// A mixed homogeneous sum needs a projective proof, including the point at infinity.
pub(super) fn requires_product(e: &Expr, x: &SymbolId) -> bool {
    let Expr::Rel(RelOp::Eq, a, b) = e else {
        return false;
    };
    if !matches!(a.as_ref(), Expr::Add(_)) && !matches!(b.as_ref(), Expr::Add(_)) {
        return false;
    }
    project(e, x).is_some_and(|(freq, _, _, mixed)| freq.is_one() && mixed)
}

fn remove(roots: &mut Vec<Q>, v: &Expr) -> Option<()> {
    let value = Q::try_from_expr(v).ok()??;
    let i = roots.iter().position(|q| q == &value)?;
    roots.remove(i);
    Some(())
}

fn is_trig_u(e: &Expr, kind: FuncKind, x: &SymbolId, freq: &Rat) -> bool {
    let Expr::Func(k, args) = e else {
        return false;
    };
    if *k != kind || args.len() != 1 {
        return false;
    }
    parse_angle(&args[0], x).is_some_and(|(slope, q)| slope == *freq && q == 0)
}

fn product(
    relation: &Expr,
    x: &SymbolId,
    freq: &Rat,
    mut roots: Vec<Q>,
    mut pole: bool,
) -> Option<()> {
    let Expr::Rel(RelOp::Eq, l, r) = relation else {
        return None;
    };
    if **r != Expr::int(0) {
        return None;
    }
    let items = match l.as_ref() {
        Expr::Mul(v) => v.as_slice(),
        e => std::slice::from_ref(e),
    };
    for term in items {
        if pole && is_trig_u(term, FuncKind::Cos, x, freq) {
            pole = false;
            continue;
        }
        if is_trig_u(term, FuncKind::Sin, x, freq) {
            remove(&mut roots, &Expr::int(0))?;
            continue;
        }
        let Expr::Add(args) = term else { return None };
        let [s, Expr::Mul(v)] = args.as_slice() else {
            return None;
        };
        let [minus, value, c] = v.as_slice() else {
            return None;
        };
        if !is_trig_u(s, FuncKind::Sin, x, freq)
            || !is_trig_u(c, FuncKind::Cos, x, freq)
            || *minus != Expr::int(-1)
        {
            return None;
        }
        remove(&mut roots, value)?;
    }
    (!pole && roots.is_empty()).then_some(())
}

fn remove_val(roots: &mut Vec<Q>, value: &Q) -> Option<()> {
    let i = roots.iter().position(|q| q == value)?;
    roots.remove(i);
    Some(())
}

fn special_tan_value(pi_mult: &Rat) -> Option<Option<Q>> {
    let twelfths = pi_mult.checked_mul(&Rat::from_i64(12)).ok()?;
    if !twelfths.is_integer() {
        return None;
    }
    let three = Int::from_i64(3);
    let third = Rat::new(Int::from_i64(1), three.clone()).ok()?;
    match twelfths.numer().to_i64()?.rem_euclid(12) {
        6 => Some(None),
        0 => Some(Some(Q::from_rat(&Rat::zero()))),
        2 => Some(Some(Q::new(Rat::zero(), third, three).ok()?)),
        3 => Some(Some(Q::from_rat(&Rat::one()))),
        4 => Some(Some(Q::new(Rat::zero(), Rat::one(), three).ok()?)),
        8 => Some(Some(Q::new(Rat::zero(), Rat::from_i64(-1), three).ok()?)),
        9 => Some(Some(Q::from_rat(&Rat::from_i64(-1)))),
        10 => Some(Some(Q::new(Rat::zero(), third.neg_val(), three).ok()?)),
        _ => None,
    }
}

fn family_tan_value(base: &Expr, freq: &Rat) -> Option<Option<Q>> {
    if *base == Expr::int(0) {
        return Some(Some(Q::from_rat(&Rat::zero())));
    }
    if let Some(m) = super::trig_equiv_angles::pi_multiple(base) {
        return special_tan_value(&m.checked_mul(freq).ok()?);
    }
    let inv = freq.checked_recip().ok()?;
    let (coeff, arg) = match base {
        Expr::Func(FuncKind::Atan, args) if args.len() == 1 => (Rat::one(), &args[0]),
        Expr::Mul(items) if items.len() == 2 => {
            if let Some(r) = rat_of(&items[0]) {
                let Expr::Func(FuncKind::Atan, args) = &items[1] else {
                    return None;
                };
                if args.len() != 1 {
                    return None;
                }
                (r, &args[0])
            } else {
                let r = rat_of(&items[1])?;
                let Expr::Func(FuncKind::Atan, args) = &items[0] else {
                    return None;
                };
                if args.len() != 1 {
                    return None;
                }
                (r, &args[0])
            }
        }
        _ => return None,
    };
    let sign = if coeff == inv {
        1
    } else if coeff == inv.neg_val() {
        -1
    } else {
        return None;
    };
    let mut val = Q::try_from_expr(arg).ok()??;
    if sign < 0 {
        val = Q::from_rat(&Rat::from_i64(-1)).checked_mul(&val).ok()?;
    }
    Some(Some(val))
}

pub(super) fn valid(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    let var = ctx.target_var?;
    let (freq, mut roots, mut pole, _) = project(ctx.original_problem, var)?;
    product(&step.after, var, &freq, roots.clone(), pole)?;
    if step.kind == StepKind::Transform {
        if !super::chain_equiv::chain_equiv(&step.before, ctx.original_problem) {
            return None;
        }
        if ctx.answer.is_none() {
            return Some(true);
        }
    } else if step.before != step.after {
        return None;
    }
    let Answer::PeriodicSet {
        var: x,
        families,
        completeness: Completeness::Complete,
    } = ctx.answer?
    else {
        return None;
    };
    if var != x || families.is_empty() {
        return None;
    }
    let expected_period = freq.checked_recip().ok()?;
    for f in families {
        if &f.param == x
            || super::trig_equiv_angles::pi_multiple(&f.period) != Some(expected_period.clone())
        {
            return None;
        }
        match family_tan_value(&f.base, &freq)? {
            None if pole => pole = false,
            None => return None,
            Some(val) => remove_val(&mut roots, &val)?,
        }
    }
    Some(!pole && roots.is_empty())
}
