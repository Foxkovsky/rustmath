//! Verify homogeneous sine/cosine equations in projective coordinates.
use super::obligations::VerificationContext;
use crate::ast::{
    Answer, Completeness, Expr, FuncKind, MathConst, RelOp, Step, StepKind, SymbolId,
};
use crate::canon::surd::QuadSurd as Q;
use crate::num::Rat;
use crate::poly::{multivar::MultiPoly, unipoly::UniPoly};

fn formal(e: &Expr, x: &SymbolId) -> Option<MultiPoly> {
    match e {
        Expr::Func(f, args) if args == &[Expr::Symbol(x.clone())] => {
            let name = match f {
                FuncKind::Sin => "s",
                FuncKind::Cos => "c",
                _ => return None,
            };
            Some(MultiPoly::var(SymbolId::new(name)))
        }
        Expr::Add(v) => v
            .iter()
            .try_fold(MultiPoly::zero(), |p, t| p.checked_add(&formal(t, x)?).ok()),
        Expr::Mul(v) => v
            .iter()
            .try_fold(MultiPoly::one(), |p, t| p.checked_mul(&formal(t, x)?).ok()),
        Expr::Pow(b, k) => {
            let Expr::Int(n) = k.as_ref() else {
                return None;
            };
            let count = n.to_i64().filter(|n| (1..=3).contains(n))?;
            let a = formal(b, x)?;
            (0..count).try_fold(MultiPoly::one(), |p, _| p.checked_mul(&a).ok())
        }
        Expr::Int(_) | Expr::Rat(_) => MultiPoly::from_expr(e).ok()?,
        _ => None,
    }
}
fn project(e: &Expr, x: &SymbolId) -> Option<(Vec<Q>, bool, bool)> {
    if e.node_count() > 96 || e.depth() > 14 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, a, b) = e else {
        return None;
    };
    let p = formal(a, x)?.checked_sub(&formal(b, x)?).ok()?;
    let degree = p.terms().keys().map(|m| m.values().sum::<u32>()).max()?;
    if !(2..=3).contains(&degree) {
        return None;
    }
    let mut coeffs = vec![Rat::zero(); degree as usize + 1];
    for (m, v) in p.terms() {
        if m.is_empty() && degree == 2 {
            for i in [0, 2] {
                coeffs[i] = coeffs[i].checked_add(v).ok()?
            }
        } else {
            if m.values().sum::<u32>() != degree {
                return None;
            }
            let i = *m.get(&SymbolId::new("s")).unwrap_or(&0) as usize;
            coeffs[i] = coeffs[i].checked_add(v).ok()?;
        }
    }
    let polynomial = UniPoly::from_coeffs(coeffs).ok()?;
    let pole = polynomial.coeff(degree as usize).is_zero();
    let mixed = p.terms().keys().any(|m| m.len() == 2);
    Some((super::interval_scan::roots_of(&polynomial)?, pole, mixed))
}
/// A mixed homogeneous sum needs a projective proof, including the point at infinity.
pub(super) fn requires_product(e: &Expr, x: &SymbolId) -> bool {
    let Expr::Rel(RelOp::Eq, a, b) = e else {
        return false;
    };
    if !matches!(a.as_ref(), Expr::Add(_)) && !matches!(b.as_ref(), Expr::Add(_)) {
        return false;
    }
    project(e, x).is_some_and(|(_, _, mixed)| mixed)
}
fn remove(roots: &mut Vec<Q>, v: &Expr) -> Option<()> {
    let value = Q::try_from_expr(v).ok()??;
    let i = roots.iter().position(|q| q == &value)?;
    roots.remove(i);
    Some(())
}
fn product(relation: &Expr, x: &SymbolId, mut roots: Vec<Q>, mut pole: bool) -> Option<()> {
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
    let cos = Expr::func(FuncKind::Cos, vec![Expr::Symbol(x.clone())]);
    let sin = Expr::func(FuncKind::Sin, vec![Expr::Symbol(x.clone())]);
    for term in items {
        if pole && *term == cos {
            pole = false;
            continue;
        }
        if *term == sin {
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
        if s != &sin || c != &cos || *minus != Expr::int(-1) {
            return None;
        }
        remove(&mut roots, value)?;
    }
    (!pole && roots.is_empty()).then_some(())
}

pub(super) fn valid(ctx: &VerificationContext<'_>, step: &Step) -> Option<bool> {
    let var = ctx.target_var?;
    let (mut roots, mut pole, _) = project(ctx.original_problem, var)?;
    product(&step.after, var, roots.clone(), pole)?;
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
    let pi = Expr::Const(MathConst::Pi);
    for f in families {
        if &f.param == x || f.period != pi {
            return None;
        }
        if pole && f.base == Expr::mul(vec![Expr::rat(1, 2), pi.clone()]) {
            pole = false;
            continue;
        }
        if f.base == Expr::int(0) {
            remove(&mut roots, &f.base)?;
            continue;
        }
        let Expr::Func(FuncKind::Atan, values) = &f.base else {
            return None;
        };
        let [arg] = values.as_slice() else {
            return None;
        };
        remove(&mut roots, arg)?;
    }
    Some(!pole && roots.is_empty())
}
