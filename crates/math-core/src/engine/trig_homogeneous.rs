//! Homogenize the constant with sin² + cos², then retain the missing
//! projective point cos(x) = 0 whenever the tangent polynomial loses degree.
use super::{ineq_roots, kernels, m3_trig_eq, m3_trig_steps};
use crate::ast::{Expr, FuncKind, MathConst, Obligation, RelOp, StepKind, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly as P;

fn monomial(term: &Expr, x: &SymbolId) -> Option<(usize, usize, Rat)> {
    let mut s = 0;
    let mut c = 0;
    let mut scalar = Rat::one();
    let items = match term {
        Expr::Mul(v) => v.as_slice(),
        _ => std::slice::from_ref(term),
    };
    for item in items {
        if let Some(value) = crate::canon::eval::as_rat(item) {
            scalar = scalar.checked_mul(&value).ok()?;
            continue;
        }
        let (atom, k) = if let Expr::Pow(base, exp) = item {
            let Expr::Int(i) = exp.as_ref() else {
                return None;
            };
            (
                base.as_ref(),
                i.to_i64().filter(|n| (1..=3).contains(n))? as usize,
            )
        } else {
            (item, 1)
        };
        let Expr::Func(kind, args) = atom else {
            return None;
        };
        if args != &[Expr::Symbol(x.clone())] {
            return None;
        }
        match kind {
            FuncKind::Sin => s += k,
            FuncKind::Cos => c += k,
            _ => return None,
        }
    }
    Some((s, c, scalar))
}

fn polynomial(problem: &Expr, x: &SymbolId) -> Option<(P, bool)> {
    if problem.node_count() > 96 || problem.depth() > 14 {
        return None;
    }
    let residual = super::poly_extract::equation_residual(problem)?;
    let expanded = crate::canon::canon_expand(&residual).ok()?;
    let Expr::Add(items) = expanded else {
        return None;
    };
    let mut coeffs = vec![Rat::zero(); 4];
    let mut constant = Rat::zero();
    let mut degree = 0;
    for term in &items {
        let (s, c, v) = monomial(term, x)?;
        if s + c == 0 {
            constant = constant.checked_add(&v).ok()?;
            continue;
        }
        if !(2..=3).contains(&(s + c)) || (degree > 0 && degree != s + c) {
            return None;
        }
        degree = s + c;
        coeffs[s] = coeffs[s].checked_add(&v).ok()?;
    }
    if degree == 2 {
        for i in [0, 2] {
            coeffs[i] = coeffs[i].checked_add(&constant).ok()?;
        }
    } else if degree != 3 || !constant.is_zero() {
        return None;
    }
    let poly = P::from_coeffs(coeffs).ok()?;
    let pole = poly.degree()? < degree;
    Some((poly, pole))
}

pub(super) fn solve(problem: &Expr, x: &SymbolId) -> Option<kernels::KernelOutcome> {
    let (p, pole) = polynomial(problem, x)?;
    let roots = ineq_roots::roots_of(&p).ok()?;
    let mut factors = vec![];
    let mut families = vec![];
    let cos = Expr::func(FuncKind::Cos, vec![Expr::Symbol(x.clone())]);
    let pi = Expr::Const(MathConst::Pi);
    if pole {
        factors.push(cos.clone());
        families.push((Expr::mul(vec![Expr::rat(1, 2), pi.clone()]), pi.clone()));
    }
    for root in roots {
        let sin = Expr::func(FuncKind::Sin, vec![Expr::Symbol(x.clone())]);
        let arg = root.to_expr();
        let base = if root.is_zero() {
            Expr::int(0)
        } else {
            Expr::func(FuncKind::Atan, vec![arg.clone()])
        };
        let factor = if root.is_zero() {
            sin
        } else {
            Expr::add(vec![sin, Expr::mul(vec![Expr::int(-1), arg, cos.clone()])])
        };
        families.push((base, pi.clone()));
        factors.push(factor);
    }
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
    out.step.kind = StepKind::Transform;
    out.step.rule = Some("kernel_zero_product_split");
    out.extra_steps.push((
        Some("trig_eq_basic"),
        m3_trig_steps::final_step(&reduced, Obligation::TrigEquationProof),
    ));
    Some(out)
}
