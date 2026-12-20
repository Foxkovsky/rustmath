//! Factor a finite Fourier sum using binomials z^m - exp(i j π/12).
use super::{kernels, m3_trig_eq, m3_trig_steps};
use crate::ast::{Expr, FuncKind, MathConst, Obligation, RelOp, StepKind, SymbolId};
use crate::num::cyclotomic::{Coeff, Poly};
use crate::num::harmonic::{Phase, freq_scale, numerator_scaled_ext};

fn divide(input: &Poly, m: i64, j: i64) -> Option<Poly> {
    let mut rem = input.clone();
    let mut out = Poly::default();
    let root = Coeff::unit(j, 1)?;
    while let Some((degree, leading)) = rem.0.pop_last() {
        if degree < m {
            return None;
        }
        out.insert(degree - m, leading)?;
        rem.insert(degree - m, leading.times(root)?)?;
    }
    Some(out)
}

fn factor(input: &Poly, factors: &mut Vec<Phase>, budget: &mut usize) -> Option<()> {
    let degree = *input.0.keys().next_back()?;
    if degree == 0 || input.excludes_unit_roots() == Some(true) {
        return Some(());
    }
    if degree > 64 || factors.len() >= 16 {
        return None;
    }
    for m in (1..=degree).rev() {
        for j in -11..=12 {
            *budget = budget.checked_sub(1)?;
            if let Some(q) = divide(input, m, j) {
                factors.push((m, j));
                if factor(&q, factors, budget).is_some() {
                    return Some(());
                }
                factors.pop();
            }
        }
    }
    None
}

fn even_power(e: &Expr, var: &SymbolId) -> Option<(FuncKind, i64)> {
    let Expr::Pow(b, k) = e else { return None };
    let (Expr::Func(kind, args), Expr::Int(n)) = (b.as_ref(), k.as_ref()) else {
        return None;
    };
    let degree = n.to_i64()?;
    (args == &[Expr::Symbol(var.clone())] && degree >= 2 && degree % 2 == 0)
        .then_some((*kind, degree))
}
fn extremal(e: &Expr, var: &SymbolId) -> Option<()> {
    let Expr::Rel(RelOp::Eq, a, b) = e else {
        return None;
    };
    let Expr::Add(items) = (if **b == Expr::int(1) {
        a
    } else if **a == Expr::int(1) {
        b
    } else {
        return None;
    })
    .as_ref() else {
        return None;
    };
    let [l, r] = items.as_slice() else {
        return None;
    };
    let (f, m) = even_power(l, var)?;
    let (g, n) = even_power(r, var)?;
    use FuncKind::{Cos, Sin};
    (matches!((f, g), (Sin, Cos) | (Cos, Sin)) && m.max(n) > 2).then_some(())
}

fn pi(n: i64, d: i64) -> Expr {
    match n {
        0 => Expr::int(0),
        _ if n == d => Expr::Const(MathConst::Pi),
        _ => Expr::mul(vec![Expr::rat(n, d), Expr::Const(MathConst::Pi)]),
    }
}
fn sine((m, j): Phase, var: &SymbolId, scale: i64) -> Expr {
    let x = Expr::Symbol(var.clone());
    let den = 2 * scale;
    let mx = if m == den {
        x
    } else {
        Expr::mul(vec![Expr::rat(m, den), x])
    };
    let arg = if j == 0 {
        mx
    } else {
        Expr::add(vec![mx, pi(-j, 24)])
    };
    Expr::func(FuncKind::Sin, vec![arg])
}

fn families(
    factors: &[Phase],
    poles: &[Phase],
    extra_denoms: &[Poly],
    scale: i64,
) -> Option<Vec<(Expr, Expr)>> {
    let mut out = Vec::new();
    for &(m, j) in factors {
        let mut bases = Vec::new();
        for k in 0..m {
            let b = (j + 24 * k).rem_euclid(24 * m);
            if poles.iter().any(|&(n, p)| (b * n - m * p) % (24 * m) == 0) {
                continue;
            }
            if !extra_denoms.is_empty() {
                if b % m != 0 {
                    return None;
                }
                let phase_j = b / m;
                let mut is_pole = false;
                for d in extra_denoms {
                    if d.eval_unit(phase_j)? == Coeff::default() {
                        is_pole = true;
                        break;
                    }
                }
                if is_pole {
                    continue;
                }
            }
            bases.push(b);
        }
        if bases.len() == m as usize {
            let family = (pi(scale * j.rem_euclid(24), 12 * m), pi(2 * scale, m));
            if !out.contains(&family) {
                out.push(family)
            }
        } else {
            for b in bases {
                let family = (pi(scale * b, 12 * m), pi(2 * scale, 1));
                if !out.contains(&family) {
                    out.push(family)
                }
            }
        }
    }
    Some(out)
}

fn fourier(problem: &Expr, var: &SymbolId) -> Option<kernels::KernelOutcome> {
    let extremum = extremal(problem, var).is_some();
    let (factors, poles, extra_denoms, scale) = if extremum {
        (vec![(4, 0)], vec![], vec![], 1_i64)
    } else {
        let scale = freq_scale(problem, var)?;
        let (p, poles, extra_denoms) = numerator_scaled_ext(problem, var, scale)?;
        let mut factors = vec![];
        factor(&p, &mut factors, &mut 8192)?;
        (factors, poles, extra_denoms, scale)
    };
    if factors.is_empty() {
        return None;
    }
    let roots = families(&factors, &poles, &extra_denoms, scale)?;
    if roots.is_empty() {
        return None;
    }
    let mut terms: Vec<_> = factors.iter().map(|&f| sine(f, var, scale)).collect();
    let lhs = if terms.len() == 1 {
        terms.pop()?
    } else {
        Expr::mul(terms)
    };
    let reduced = Expr::rel(RelOp::Eq, lhs, Expr::int(0));
    let answer = m3_trig_eq::periodic_answer(problem, var, &roots);
    let mut out = kernels::outcome(
        reduced.clone(),
        Obligation::TrigEquationProof,
        Some(answer),
        vec![],
    );
    out.guards = m3_trig_eq::trig_domain_guards(problem);
    out.step.kind = StepKind::Transform;
    out.step.rule = Some(if extremum {
        "trig_eval_special_angles"
    } else if factors.len() == 1 {
        "trig_eq_principal_angle"
    } else {
        "kernel_zero_product_split"
    });
    out.extra_steps.push((
        Some("trig_eq_scale_period"),
        m3_trig_steps::final_step(&reduced, Obligation::TrigEquationProof),
    ));
    Some(out)
}

pub(super) fn solve(problem: &Expr, var: &SymbolId) -> Option<kernels::KernelOutcome> {
    fourier(problem, var).or_else(|| super::trig_homogeneous::solve(problem, var))
}
pub(super) fn candidate(
    rule: &str,
    form: Option<&super::m3_trig_eq_forms::TrigEqForm>,
    problem: &Expr,
    x: &SymbolId,
) -> Option<kernels::KernelOutcome> {
    use super::m3_trig_eq_forms::TrigEqForm::{FactoredProduct, LinearFamilies};
    if rule != "trig_eq_basic" {
        return None;
    }
    let sum = matches!(problem,Expr::Rel(_,a,b) if matches!(a.as_ref(),Expr::Add(_))||matches!(b.as_ref(),Expr::Add(_)));
    match form {
        None => solve(problem, x),
        Some(super::m3_trig_eq_forms::TrigEqForm::Quadratic {
            func: FuncKind::Tan,
            ..
        }) if sum => solve(problem, x),
        Some(LinearFamilies { .. } | FactoredProduct { .. }) if sum => solve(problem, x),
        _ => None,
    }
}
