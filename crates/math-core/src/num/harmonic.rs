//! Exact Euler expansion for rational frequencies (`scale in 1..=4`) and multiples of `pi/12`.
//! Keeps every denominator factor to exclude tangent, cotangent, secant, cosecant, and reciprocal poles.

use super::Rat;
use super::cyclotomic::Poly;
use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};

#[derive(Clone)]
struct Fraction(Poly, Poly);
impl Fraction {
    fn number(n: i128, d: i128) -> Option<Self> {
        Some(Self(Poly::scalar(n)?, Poly::scalar(d)?))
    }
    fn mul(&self, b: &Self) -> Option<Self> {
        Some(Self(self.0.mul(&b.0)?, self.1.mul(&b.1)?))
    }
    fn add(&self, b: &Self) -> Option<Self> {
        Some(Self(
            self.0.mul(&b.1)?.add(&self.1.mul(&b.0)?)?,
            self.1.mul(&b.1)?,
        ))
    }
}

/// A pole or zero occurs when `frequency * (x / scale) = phase * pi / 12 (mod 2*pi)`.
pub(crate) type Phase = (i64, i64);

fn rat_from_expr(e: &Expr) -> Option<Rat> {
    match e {
        Expr::Int(i) => Some(Rat::from_int(i.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Pow(b, k) => {
            let base = rat_from_expr(b)?;
            let Expr::Int(v) = k.as_ref() else {
                return None;
            };
            let exp = i32::try_from(v.to_i64()?).ok()?;
            if exp.unsigned_abs() > 8 || (exp < 0 && base.is_zero()) {
                return None;
            }
            base.checked_pow(exp).ok()
        }
        Expr::Mul(items) => {
            let mut acc = Rat::one();
            for item in items {
                acc = acc.checked_mul(&rat_from_expr(item)?).ok()?;
            }
            Some(acc)
        }
        _ => None,
    }
}

enum LinearAtom {
    Var,
    Pi,
}

fn split_linear_term(term: &Expr, var: &SymbolId) -> Option<(Rat, LinearAtom)> {
    if let Expr::Symbol(s) = term {
        return (s == var).then_some((Rat::one(), LinearAtom::Var));
    }
    if matches!(term, Expr::Const(MathConst::Pi)) {
        return Some((Rat::one(), LinearAtom::Pi));
    }
    let Expr::Mul(items) = term else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut atom: Option<LinearAtom> = None;
    let mut stack: Vec<&Expr> = items.iter().collect();
    while let Some(item) = stack.pop() {
        match item {
            Expr::Mul(sub) => stack.extend(sub.iter()),
            Expr::Symbol(s) if s == var => {
                if atom.is_some() {
                    return None;
                }
                atom = Some(LinearAtom::Var);
            }
            Expr::Const(MathConst::Pi) => {
                if atom.is_some() {
                    return None;
                }
                atom = Some(LinearAtom::Pi);
            }
            other => {
                let r = rat_from_expr(other)?;
                coeff = coeff.checked_mul(&r).ok()?;
            }
        }
    }
    Some((coeff, atom?))
}

fn collect_scaled_angle_terms<'a>(
    e: &'a Expr,
    scale: &Rat,
    out: &mut Vec<(Rat, &'a Expr)>,
) -> Option<()> {
    match e {
        Expr::Add(v) => {
            for item in v {
                collect_scaled_angle_terms(item, scale, out)?;
            }
            Some(())
        }
        Expr::Mul(items) => {
            let mut add_node: Option<&Expr> = None;
            let mut rest_rat = scale.clone();
            let mut non_rat = Vec::new();
            for item in items {
                if matches!(item, Expr::Add(_)) && add_node.is_none() {
                    add_node = Some(item);
                } else if let Some(r) = rat_from_expr(item) {
                    rest_rat = rest_rat.checked_mul(&r).ok()?;
                } else {
                    non_rat.push(item);
                }
            }
            if let Some(add) = add_node
                && non_rat.is_empty()
            {
                return collect_scaled_angle_terms(add, &rest_rat, out);
            }
            out.push((scale.clone(), e));
            Some(())
        }
        other => {
            out.push((scale.clone(), other));
            Some(())
        }
    }
}

fn parse_angle_rat(e: &Expr, var: &SymbolId) -> Option<(Rat, i64)> {
    let mut terms = Vec::new();
    collect_scaled_angle_terms(e, &Rat::one(), &mut terms)?;
    let mut slope = Rat::zero();
    let mut pi_coeff = Rat::zero();
    for (scale, term) in terms {
        if let Some(r) = rat_from_expr(term) {
            if r.is_zero() {
                continue;
            }
            return None;
        }
        let (coeff, atom) = split_linear_term(term, var)?;
        let scaled = coeff.checked_mul(&scale).ok()?;
        match atom {
            LinearAtom::Var => slope = slope.checked_add(&scaled).ok()?,
            LinearAtom::Pi => pi_coeff = pi_coeff.checked_add(&scaled).ok()?,
        }
    }
    let scaled_pi = pi_coeff.checked_mul(&Rat::from_i64(12)).ok()?;
    if !scaled_pi.is_integer() {
        return None;
    }
    let shift = scaled_pi.numer().to_i64()?;
    Some((slope, shift.rem_euclid(24)))
}

fn angle(e: &Expr, var: &SymbolId, scale: i64) -> Option<Phase> {
    let (slope, shift) = parse_angle_rat(e, var)?;
    let scaled = slope.checked_mul(&Rat::from_i64(scale)).ok()?;
    if !scaled.is_integer() {
        return None;
    }
    let n = scaled.numer().to_i64()?;
    (n.abs() <= 16).then_some((n, shift))
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.abs()
}

fn collect_freq_lcm(e: &Expr, var: &SymbolId, lcm: &mut i64) -> Option<()> {
    match e {
        Expr::Func(
            FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc,
            args,
        ) if args.len() == 1 => {
            if !args[0].free_symbols().contains(var) {
                return Some(());
            }
            let (slope, _) = parse_angle_rat(&args[0], var)?;
            let d = slope.denom().to_i64()?;
            if !(1..=4).contains(&d) {
                return None;
            }
            let next = (*lcm / gcd_i64(*lcm, d)).checked_mul(d)?;
            if next > 4 {
                return None;
            }
            *lcm = next;
            Some(())
        }
        Expr::Add(v) | Expr::Mul(v) | Expr::Func(_, v) => {
            for item in v {
                collect_freq_lcm(item, var, lcm)?;
            }
            Some(())
        }
        Expr::Pow(b, k) => {
            collect_freq_lcm(b, var, lcm)?;
            collect_freq_lcm(k, var, lcm)
        }
        Expr::Rel(_, l, r) => {
            collect_freq_lcm(l, var, lcm)?;
            collect_freq_lcm(r, var, lcm)
        }
        _ => Some(()),
    }
}

/// Computes the smallest frequency scaling denominator `D in 1..=4` so `x = D * y`
/// makes every trigonometric frequency an integer.
pub(crate) fn freq_scale(problem: &Expr, var: &SymbolId) -> Option<i64> {
    let mut lcm = 1_i64;
    collect_freq_lcm(problem, var, &mut lcm)?;
    Some(lcm)
}

fn trig(
    kind: FuncKind,
    argument: &Expr,
    var: &SymbolId,
    scale: i64,
    poles: &mut Vec<Phase>,
) -> Option<Fraction> {
    let (n, s) = angle(argument, var, scale)?;
    let cos = Poly::term(n, s, 1)?.add(&Poly::term(-n, -s, 1)?)?;
    let sin = Poly::term(n, s - 6, 1)?.add(&Poly::term(-n, 6 - s, 1)?)?;
    match kind {
        FuncKind::Sin => Some(Fraction(sin, Poly::scalar(2)?)),
        FuncKind::Cos => Some(Fraction(cos, Poly::scalar(2)?)),
        FuncKind::Tan => {
            if n == 0 {
                if cos.0.is_empty() {
                    return None;
                }
            } else {
                poles.push((2 * n, 12 - 2 * s));
            }
            Some(Fraction(sin, cos))
        }
        FuncKind::Cot => {
            if n == 0 {
                if sin.0.is_empty() {
                    return None;
                }
            } else {
                poles.push((2 * n, -2 * s));
            }
            Some(Fraction(cos, sin))
        }
        FuncKind::Sec => {
            if n == 0 {
                if cos.0.is_empty() {
                    return None;
                }
            } else {
                poles.push((2 * n, 12 - 2 * s));
            }
            Some(Fraction(Poly::scalar(2)?, cos))
        }
        FuncKind::Csc => {
            if n == 0 {
                if sin.0.is_empty() {
                    return None;
                }
            } else {
                poles.push((2 * n, -2 * s));
            }
            Some(Fraction(Poly::scalar(2)?, sin))
        }
        _ => None,
    }
}

fn sqrt_int_fraction(n: i64) -> Option<Fraction> {
    if n <= 0 {
        return None;
    }
    let mut coeff = 1_i128;
    let mut core = n;
    let mut d = 2_i64;
    while d.saturating_mul(d) <= core {
        while core % (d * d) == 0 {
            coeff = coeff.checked_mul(i128::from(d))?;
            core /= d * d;
        }
        d += 1;
    }
    let radical = match core {
        1 => Poly::scalar(1)?,
        2 => Poly::term(0, 3, 1)?.add(&Poly::term(0, -3, 1)?)?,
        3 => Poly::term(0, 2, 1)?.add(&Poly::term(0, -2, 1)?)?,
        6 => {
            let s2 = Poly::term(0, 3, 1)?.add(&Poly::term(0, -3, 1)?)?;
            let s3 = Poly::term(0, 2, 1)?.add(&Poly::term(0, -2, 1)?)?;
            s2.mul(&s3)?
        }
        _ => return None,
    };
    Some(Fraction(
        radical.mul(&Poly::scalar(coeff)?)?,
        Poly::scalar(1)?,
    ))
}

fn expand_sqrt(arg: &Expr) -> Option<Fraction> {
    let r = rat_from_expr(arg)?;
    if !r.is_positive() {
        return None;
    }
    let num = sqrt_int_fraction(r.numer().to_i64()?)?;
    let den = sqrt_int_fraction(r.denom().to_i64()?)?;
    Some(Fraction(num.0.mul(&den.1)?, num.1.mul(&den.0)?))
}

fn factor_denom_poles(
    poly: &Poly,
    poles: &mut Vec<Phase>,
    extra_denoms: &mut Vec<Poly>,
) -> Option<()> {
    let mut p = poly.shifted()?;
    let mut degree = *p.0.keys().next_back()?;
    if degree > 48 {
        return None;
    }
    let mut found = Vec::new();
    for m in (1..=degree).rev() {
        for j in -11..=12 {
            while m <= degree {
                let Some(q) = p.divide_binomial(m, j) else {
                    break;
                };
                found.push((m, j));
                p = q;
                degree -= m;
            }
        }
    }
    poles.extend(found);
    if p.excludes_unit_roots() != Some(true) {
        if extra_denoms.len() >= 8 {
            return None;
        }
        extra_denoms.push(p);
    }
    Some(())
}

fn expand(
    e: &Expr,
    var: &SymbolId,
    scale: i64,
    poles: &mut Vec<Phase>,
    extra_denoms: &mut Vec<Poly>,
) -> Option<Fraction> {
    match e {
        Expr::Int(i) => Fraction::number(i.to_i64()?.into(), 1),
        Expr::Rat(r) => Fraction::number(r.numer().to_i64()?.into(), r.denom().to_i64()?.into()),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => expand_sqrt(&args[0]),
        Expr::Func(kind, args) if args.len() == 1 => trig(*kind, &args[0], var, scale, poles),
        Expr::Mul(v) | Expr::Add(v) if !v.is_empty() => {
            let multiply = matches!(e, Expr::Mul(_));
            let mut out = Fraction::number(i128::from(multiply), 1)?;
            for item in v {
                let b = expand(item, var, scale, poles, extra_denoms)?;
                out = if multiply { out.mul(&b)? } else { out.add(&b)? };
            }
            Some(out)
        }
        Expr::Pow(base, exp) => {
            let r = rat_from_expr(exp)?;
            if !r.is_integer() {
                return None;
            }
            let power = r.numer().to_i64()?;
            if !(-8..=8).contains(&power) || power == 0 {
                return None;
            }
            let mut a = expand(base, var, scale, poles, extra_denoms)?;
            if power < 0 {
                if a.0.0.is_empty() {
                    return None;
                }
                let is_const = a.0.0.len() == 1 && a.0.0.contains_key(&0);
                if !is_const {
                    factor_denom_poles(&a.0, poles, extra_denoms)?;
                }
                a = Fraction(a.1, a.0);
            }
            let count = power.unsigned_abs();
            let mut out = a.clone();
            for _ in 1..count {
                out = out.mul(&a)?;
            }
            Some(out)
        }
        _ => None,
    }
}

/// Expands `problem` at frequency scale `scale` (`1..=4`) into a shifted Laurent polynomial
/// numerator in `z = exp(i * x / scale)`, all `pi/12` denominator poles, and any non-`pi/12`
/// irreducible denominator factors (checked explicitly at every candidate root).
pub(crate) fn numerator_scaled_ext(
    problem: &Expr,
    var: &SymbolId,
    scale: i64,
) -> Option<(Poly, Vec<Phase>, Vec<Poly>)> {
    if problem.node_count() > 256 || problem.depth() > 24 || !(1..=4).contains(&scale) {
        return None;
    }
    let Expr::Rel(RelOp::Eq, a, b) = problem else {
        return None;
    };
    let mut poles = vec![];
    let mut extra_denoms = vec![];
    let left = expand(a, var, scale, &mut poles, &mut extra_denoms)?;
    let right = expand(b, var, scale, &mut poles, &mut extra_denoms)?;
    let diff = left.add(&right.mul(&Fraction::number(-1, 1)?)?)?;
    Some((diff.0.shifted()?, poles, extra_denoms))
}
