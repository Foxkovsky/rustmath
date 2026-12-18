//! Verify a displayed zero product by multiplying its unit-circle factors back.
//! Enumerate every root modulo 2π independently of the reported periods.
use super::obligations::VerificationContext;
use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, MathConst, RelOp, Step, StepKind,
    SymbolId, VerifyFailure,
};
use crate::num::{
    Int, Rat,
    cyclotomic::Poly,
    harmonic::{Phase, numerator},
};
use std::collections::BTreeSet;

fn literal(e: &Expr) -> Option<Rat> {
    match e {
        Expr::Int(i) => Rat::new(i.clone(), Int::from_i64(1)).ok(),
        Expr::Rat(r) => Some(r.clone()),
        _ => None,
    }
}

fn pi(e: &Expr) -> Option<Rat> {
    match e {
        Expr::Const(MathConst::Pi) => Some(Rat::one()),
        Expr::Mul(v) => match v.as_slice() {
            [r, Expr::Const(MathConst::Pi)] => literal(r),
            _ => None,
        },
        _ if *e == Expr::int(0) => Some(Rat::zero()),
        _ => None,
    }
}
fn integer(r: Rat, k: i64) -> Option<i64> {
    let value = r.checked_mul(&Rat::from_i64(k)).ok()?;
    value.is_integer().then(|| value.numer().to_i64())?
}
fn phase(e: &Expr, x: &SymbolId) -> Option<Phase> {
    let Expr::Func(FuncKind::Sin, args) = e else {
        return None;
    };
    let [angle] = args.as_slice() else {
        return None;
    };
    let (linear, shift) = if let Expr::Add(parts) = angle {
        let [a, b] = parts.as_slice() else {
            return None;
        };
        (a, integer(pi(b)?, -24)?)
    } else {
        (angle, 0)
    };
    let m = match linear {
        Expr::Symbol(v) if v == x => 2,
        Expr::Mul(v) => match v.as_slice() {
            [k, Expr::Symbol(s)] if s == x => integer(literal(k)?, 2)?,
            _ => return None,
        },
        _ => return None,
    };
    ((1..=48).contains(&m) && (-11..=12).contains(&shift)).then_some((m, shift))
}

// For t in [0,1], t^p <= t with strict inequality on (0,1) if p>1.
fn bounded(problem: &Expr, x: &SymbolId) -> Option<bool> {
    let Expr::Rel(RelOp::Eq, a, b) = problem else {
        return None;
    };
    let lhs = if **a == Expr::int(1) {
        b
    } else if **b == Expr::int(1) {
        a
    } else {
        return None;
    };
    let Expr::Add(terms) = lhs.as_ref() else {
        return None;
    };
    if terms.len() != 2 {
        return None;
    }
    let (mut sin, mut cos, mut strict) = (false, false, false);
    for term in terms {
        let Expr::Pow(base, exp) = term else {
            return None;
        };
        let Expr::Func(f, args) = base.as_ref() else {
            return None;
        };
        let n = integer(literal(exp)?, 1)?;
        if n < 2 || n % 2 != 0 || args != &[Expr::Symbol(x.clone())] {
            return None;
        }
        strict |= n > 2;
        sin |= *f == FuncKind::Sin;
        cos |= *f == FuncKind::Cos;
    }
    Some(sin && cos && strict)
}

fn certificate(problem: &Expr, x: &SymbolId, factors: &[Phase]) -> Option<Vec<Phase>> {
    if factors == [(4, 0)] && bounded(problem, x) == Some(true) {
        return Some(vec![]);
    }
    let (original, poles) = numerator(problem, x)?;
    let mut product = Poly::scalar(1)?;
    for &(m, j) in factors {
        product = product.mul(&Poly::term(m, 0, 1)?.add(&Poly::term(0, j, -1)?)?)?;
    }
    let leading = *original.0.values().next_back()?;
    for value in product.0.values_mut() {
        *value = value.times(leading)?
    }
    (product == original).then_some(poles)
}

fn complete(factors: &[Phase], poles: &[Phase], var: &SymbolId, answer: &Answer) -> Option<bool> {
    let Answer::PeriodicSet {
        var: x,
        families,
        completeness: Completeness::Complete,
    } = answer
    else {
        return None;
    };
    if x != var || families.is_empty() || families.len() > 48 {
        return None;
    }
    let mut roots = BTreeSet::new();
    for &(m, j) in factors {
        for k in 0..m {
            let a = (24 * k + j).rem_euclid(24 * m);
            if poles
                .iter()
                .any(|&(n, p)| (n * a).rem_euclid(24 * m) == (m * p).rem_euclid(24 * m))
            {
                continue;
            }
            roots.insert(Rat::new(Int::from_i64(a), Int::from_i64(12 * m)).ok()?);
        }
    }
    let mut actual = BTreeSet::new();
    let two = Rat::from_i64(2);
    for family in families {
        let period = pi(&family.period)?;
        let base = pi(&family.base)?;
        if &family.param == var || base.is_negative() || base >= period {
            return None;
        }
        let count = integer(two.checked_div(&period).ok()?, 1)?;
        if !(1..=48).contains(&count) {
            return None;
        }
        for k in 0..count {
            actual.insert(
                base.checked_add(&period.checked_mul(&Rat::from_i64(k)).ok()?)
                    .ok()?,
            );
        }
    }
    Some(actual == roots)
}

fn valid(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    let var = ctx.target_var?;
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    super::domain_check::check_domain(ctx.active_domain, ctx.original_problem, &step.after).ok()?;
    let Expr::Rel(RelOp::Eq, l, r) = &step.after else {
        return None;
    };
    if **r != Expr::int(0) {
        return None;
    }
    let terms = match l.as_ref() {
        Expr::Mul(items) => items.as_slice(),
        e => std::slice::from_ref(e),
    };
    if terms.is_empty() || terms.len() > 12 {
        return None;
    }
    let factors = terms
        .iter()
        .map(|v| phase(v, var))
        .collect::<Option<Vec<_>>>()?;
    let poles = certificate(ctx.original_problem, var, &factors)?;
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
    complete(&factors, &poles, var, ctx.answer?)
}
pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    if step.kind == StepKind::Conclusion
        && super::chain_equiv::is_no_op(&step.after, ctx.original_problem)
    {
        return super::trig_eq_verify::check_equation(ctx, step);
    }
    (ctx.active_domain.base_set == BaseSet::Real
        && (valid(ctx, step) == Some(true)
            || super::trig_homogeneous::valid(ctx, step) == Some(true)))
    .then_some(Confidence::Proved)
    .ok_or(VerifyFailure::NonZeroResidual)
}
