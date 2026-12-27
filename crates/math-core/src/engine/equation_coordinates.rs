//! Low-degree reductions in a radical or logarithm. The inverse substitution
//! is performed for every real root, including rejected sign branches.
use super::{
    functions_domain, ineq_roots,
    kernels::{self, KernelOutcome, KernelStep},
    poly_extract::rat_expr,
};
use crate::ast::{
    Answer, Completeness, Confidence, Expr, MethodId, Obligation, Opts, RelOp, Root, StepDetail,
    StepKind, SubProof, SubProofRole, SymbolId,
};
use crate::canon::surd::QuadSurd as Q;
use crate::num::Rat;
use crate::poly::unipoly::{
    UniPoly as P,
    coordinate::{self, Shape as S},
};
use std::collections::BTreeSet;

fn reduction(shape: &S, x: &SymbolId) -> Option<(P, Expr)> {
    let square = |p: &P| p.checked_mul(p).ok();
    let poly = match shape {
        S::Nested(p, c) => {
            let k = P::constant(c.clone());
            return Some((
                p.checked_sub(&k)
                    .ok()?
                    .checked_mul(&p.checked_add(&k).ok()?)
                    .ok()?,
                Expr::func(crate::ast::FuncKind::Abs, vec![Expr::Symbol(x.clone())]),
            ));
        }
        S::Common(c) => return Some((c.reduced.clone(), c.atom(x))),
        S::Triple(a, b, c) => {
            let delta = c.checked_sub(a).ok()?.checked_sub(b).ok()?;
            let product = a
                .checked_mul(b)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?;
            square(&delta)?.checked_sub(&product).ok()?
        }
        S::Power(n, a, b, c) => {
            return Some((
                P::from_coeffs(vec![c.clone(), b.clone(), a.clone()]).ok()?,
                Expr::pow(Expr::Symbol(x.clone()), Expr::int(*n)),
            ));
        }
        S::Isolated(p, n, a, c) => {
            let target = c.neg_val().checked_div(a).ok()?.checked_pow(*n).ok()?;
            p.checked_sub(&P::constant(target)).ok()?
        }
        S::FracPower { p, m, n, a, c } => return frac_power::reduction(p, *m, *n, a, c, x),
        S::Variable(p, k, d) => {
            let weight = Rat::one().checked_sub(k).ok()?.checked_pow(2).ok()?;
            square(p)?
                .checked_sub(&d.checked_scale(&weight).ok()?)
                .ok()?
        }
        S::Reciprocal { atom, a, b, c, .. } => {
            return Some((
                P::from_coeffs(vec![b.clone(), c.clone(), a.clone()]).ok()?,
                atom.clone(),
            ));
        }
        S::Offset { atom, p, q, u, c } => return offset_reduction(atom, p, q, u, c),
        S::Log {
            polynomial, atom, ..
        } => return Some((polynomial.clone(), atom.clone())),
    };
    Some((poly, Expr::Symbol(x.clone())))
}

fn logarithmic(base: &Rat, argument: &P, t: &Q) -> Option<Expr> {
    if t.b().is_zero() && t.a().is_integer() {
        let k = i32::try_from(t.a().numer().to_i64()?)
            .ok()
            .filter(|n| (-32..=32).contains(n))?;
        let x = base
            .checked_pow(k)
            .ok()?
            .checked_sub(&argument.coeff(0))
            .ok()?
            .checked_div(&argument.coeff(1))
            .ok()?;
        return Some(rat_expr(&x));
    }
    (argument.coeff(0).is_zero() && argument.coeff(1).is_one())
        .then(|| Expr::pow(rat_expr(base), t.to_expr()))
}

fn common_preimage(c: &coordinate::common::Coordinate, t: &Q) -> Option<Vec<(Expr, bool)>> {
    if c.n.is_multiple_of(2) && t.sign_real().ok()?.is_lt() {
        return Some(vec![]);
    }
    let (x, valid) = if c.stride == 1 {
        (
            t.checked_pow(c.n).ok()?.to_expr(),
            !c.denominator.eval_surd(t).ok()?.is_zero(),
        )
    } else if *t == Q::from_rat(&Rat::one()) {
        (Expr::int(1), true)
    } else {
        (
            Expr::pow(t.to_expr(), Expr::rat(i64::from(c.n), c.stride as i64)),
            true,
        )
    };
    Some(vec![(x, valid)])
}
fn log_candidate(argument: &P, base: &Rat, excluded: &[P], t: &Q) -> Option<Vec<(Expr, bool)>> {
    let x = logarithmic(base, argument, t)?;
    if !excluded.is_empty() {
        let point = Q::try_from_expr(&x).ok()??;
        for hole in excluded {
            if hole.eval_surd(&point).ok()?.is_zero() {
                return Some(vec![(x, false)]);
            }
        }
    }
    Some(vec![(x, true)])
}
fn back(shape: &S, t: &Q) -> Option<Vec<(Expr, bool)>> {
    let nonnegative = |v: &Q| Some(!v.sign_real().ok()?.is_lt());
    let good = match shape {
        S::Nested(..) => {
            if !nonnegative(t)? {
                return Some(vec![]);
            }
            let minus = t.checked_mul(&Q::from_rat(&Rat::from_i64(-1))).ok()?;
            return Some(vec![(t.to_expr(), true), (minus.to_expr(), true)]);
        }
        S::Common(c) => return common_preimage(c, t),
        S::Log {
            argument,
            base,
            excluded,
            ..
        } => {
            return log_candidate(argument, base, excluded, t);
        }
        S::Triple(a, b, c) => {
            let aa = a.eval_surd(t).ok()?;
            let bb = b.eval_surd(t).ok()?;
            let cc = c.eval_surd(t).ok()?;
            nonnegative(&aa)?
                && nonnegative(&bb)?
                && cc.cmp_real(&aa.checked_add(&bb).ok()?).ok()?.is_ge()
        }
        S::Variable(p, k, d) => {
            let base = d.eval_surd(t).ok()?;
            base.sign_real().ok()?.is_gt()
                && base != Q::from_rat(&Rat::one())
                && p.eval_surd(t).ok()?.sign_real().ok()? == Rat::one().cmp(k)
        }
        S::Isolated(..) => true,
        S::FracPower { p, m, n, .. } => return frac_power::back(p, *m, *n, t),
        S::Power(n, ..) => {
            let negative = t.sign_real().ok()?.is_lt();
            if n % 2 == 0 && negative {
                return Some(vec![]);
            }
            let arg = if negative {
                t.checked_mul(&Q::from_rat(&Rat::from_i64(-1)))
                    .ok()?
                    .to_expr()
            } else {
                t.to_expr()
            };
            let root = Expr::func(crate::ast::FuncKind::Root, vec![Expr::int(*n), arg]);
            let minus = Expr::mul(vec![Expr::int(-1), root.clone()]);
            return Some(if n % 2 == 0 {
                vec![(root, true), (minus, true)]
            } else {
                vec![(if negative { minus } else { root }, true)]
            });
        }
        S::Reciprocal { p, q, n, .. } => return inverse(p, q, *n, t, !t.is_zero()),
        S::Offset { p, q, .. } => return inverse(p, q, 2, t, true),
    };
    Some(vec![(t.to_expr(), good)])
}
fn inverse(p: &P, q: &P, n: u32, t: &Q, allowed: bool) -> Option<Vec<(Expr, bool)>> {
    let power = t.checked_pow(n).ok()?;
    if !power.b().is_zero() {
        return None;
    }
    let equation = p.checked_sub(&q.checked_scale(power.a()).ok()?).ok()?;
    if equation.is_zero() {
        return None;
    }
    let sign = allowed && (n % 2 == 1 || !t.sign_real().ok()?.is_lt());
    ineq_roots::roots_of(&equation)
        .ok()?
        .into_iter()
        .map(|x| {
            let valid = sign && !q.eval_surd(&x).ok()?.is_zero();
            Some((x.to_expr(), valid))
        })
        .collect()
}

fn candidates(shape: &S, p: &P) -> Option<(Answer, Vec<Expr>)> {
    if let S::Common(c) = shape
        && p.degree() == Some(3)
    {
        return cubic(c);
    }
    let mut keep = BTreeSet::new();
    let mut reject = BTreeSet::new();
    for t in ineq_roots::roots_of(p).ok()? {
        for (x, ok) in back(shape, &t)? {
            if ok {
                keep.insert(x);
            } else {
                reject.insert(x);
            }
        }
    }
    if keep.is_empty() {
        if matches!(shape, S::Log { excluded, .. } if !excluded.is_empty()) && !reject.is_empty() {
            return Some((
                Answer::NoSolution {
                    base_set: crate::ast::BaseSet::Real,
                },
                reject.into_iter().collect(),
            ));
        }
        return None;
    }
    let discarded = reject.difference(&keep).cloned().collect();
    let roots = keep
        .into_iter()
        .map(|expr| Root {
            expr,
            multiplicity: 1,
        })
        .collect();
    Some((
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        },
        discarded,
    ))
}
// t^3 - 3a t^2 - b = 0, with a,b positive: t=a+u+v and uv=a².
fn cubic(c: &coordinate::common::Coordinate) -> Option<(Answer, Vec<Expr>)> {
    let p = c.reduced.monic().ok()?;
    let a = p.coeff(2).neg_val().checked_div(&Rat::from_i64(3)).ok()?;
    let b = p.coeff(0).neg_val();
    if !a.is_positive() || !b.is_positive() || !p.coeff(1).is_zero() || c.denominator != P::one() {
        return None;
    }
    let half = b
        .checked_div(&Rat::from_i64(2))
        .ok()?
        .checked_add(&a.checked_pow(3).ok()?)
        .ok()?;
    let delta = half
        .checked_pow(2)
        .ok()?
        .checked_sub(&a.checked_pow(6).ok()?)
        .ok()?;
    let d = Q::from_sqrt_rat(&delta).ok()?;
    let h = Q::from_rat(&half);
    let cube = |v: Q| Expr::root(Expr::int(3), v.to_expr());
    let t = Expr::add(vec![
        rat_expr(&a),
        cube(h.checked_add(&d).ok()?),
        cube(h.checked_sub(&d).ok()?),
    ]);
    let expr = Expr::pow(t, Expr::int(i64::from(c.n)));
    Some((
        Answer::RootSet {
            roots: vec![Root {
                expr,
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        },
        vec![],
    ))
}
fn proof(p: &P, var: &SymbolId) -> Option<StepDetail> {
    let equation = Expr::rel(RelOp::Eq, p.to_expr(var), Expr::int(0));
    let s = super::solve(&equation, &Opts::new().with_target_var(var.clone())).ok()?;
    if s.confidence != Confidence::Proved || !matches!(s.answer, Answer::RootSet { .. }) {
        return None;
    }
    Some(StepDetail::SubProof(Box::new(SubProof {
        role: SubProofRole::ReducedEquation,
        problem: s.problem,
        method: s.method,
        target_vars: s.target_vars,
        domain: s.domain,
        steps: s.steps,
        answer: s.answer,
        confidence: s.confidence,
    })))
}

fn applicable(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::AbsoluteEqSplit
            | MethodId::LogarithmicEqStandard
            | MethodId::RadicalEqIsolateSquare
            | MethodId::HigherPolyRationalRoots
    )
}
#[path = "equation_frac_power.rs"]
mod frac_power;
#[path = "equation_mixed.rs"]
mod mixed;
pub(super) fn solve(problem: &Expr, var: &SymbolId, method: MethodId) -> Option<KernelOutcome> {
    if matches!(
        method,
        MethodId::LogarithmicEqStandard | MethodId::ExponentialEqStandard
    ) && let Some(result) = mixed::solve(problem, var)
    {
        return Some(result);
    }
    applicable(method).then_some(())?;
    solve_coordinate(problem, var, method)
}

fn reduction_rule(method: MethodId, shape: &S) -> &'static str {
    match shape {
        _ if method == MethodId::LogarithmicEqStandard => "kernel_apply_log_rules",
        S::Power(..) => "kernel_normalize_standard_form",
        S::Common(c) if c.denominator == P::one() => "kernel_normalize_standard_form",
        S::Isolated(..) | S::FracPower { .. } | S::Triple(..) | S::Nested(..) => {
            "kernel_raise_both_sides"
        }
        _ => "kernel_clear_denominators",
    }
}

fn solve_coordinate(problem: &Expr, var: &SymbolId, method: MethodId) -> Option<KernelOutcome> {
    let shape = coordinate::parse(problem, var)?;
    if let Some(empty) = frac_power_no_solution(problem, &shape) {
        return Some(empty);
    }
    let (p, atom) = reduction(&shape, var)?;
    if !(1..=2).contains(&p.degree()?) && !matches!(shape, S::Common(_) | S::Nested(..)) {
        return None;
    }
    let symbol = if atom == Expr::Symbol(var.clone()) {
        var.clone()
    } else if var.as_str() == "t" {
        SymbolId::new("u")
    } else {
        SymbolId::new("t")
    };
    let relation = Expr::rel(
        RelOp::Eq,
        super::limits_helpers::substitute(&p.to_expr(&symbol), &symbol, &atom),
        Expr::int(0),
    );
    if crate::verify::is_no_op(problem, &relation) {
        return None;
    }
    let (answer, discarded) = candidates(&shape, &p)?;
    let mut out = kernels::outcome(
        relation.clone(),
        Obligation::ImplicationStep,
        Some(answer),
        vec![],
    );
    let mut guards = BTreeSet::new();
    functions_domain::collect_domain(problem, &mut guards);
    out.guards = guards.into_iter().collect();
    out.step.rule = Some(reduction_rule(method, &shape));
    attach_proof(&mut out, &relation, &p, &symbol, &atom, var)?;
    let mut last = if matches!(out.answer, Some(Answer::NoSolution { .. })) {
        let last = kernels::outcome(
            relation,
            Obligation::NoSolutionProof,
            None,
            discarded.clone(),
        );
        super::eq_kernels::with_root_checks(last, problem, var, &out.guards, &[], &discarded).step
    } else {
        kernels::outcome(
            relation,
            Obligation::DomainFilter { discarded },
            None,
            vec![],
        )
        .step
    };
    last.rule = Some("kernel_filter_domain_roots");
    out.extra_steps.push((None, last));
    Some(out)
}

fn attach_proof(
    out: &mut KernelOutcome,
    relation: &Expr,
    p: &P,
    symbol: &SymbolId,
    atom: &Expr,
    var: &SymbolId,
) -> Option<()> {
    if symbol != var {
        let line = super::m3_trig_steps::assignment(symbol.clone(), vec![atom.clone()]);
        let assign = super::m3_trig_steps::conclusion_step(
            relation,
            "int_substitution",
            Obligation::EqAddSub,
            vec![line],
        );
        out.extra_steps.push((None, assign));
    }
    if p.degree() == Some(3) {
        return Some(());
    }
    let sub = KernelStep {
        after: relation.clone(),
        obligation: Obligation::EqAddSub,
        kind: StepKind::Conclusion,
        rule: Some("system_nonlinear_solve_reduced"),
        args: vec![Expr::Symbol(symbol.clone())],
        detail: Some(proof(p, symbol)?),
        substeps: vec![],
    };
    out.extra_steps.push((None, sub));
    Some(())
}

fn offset_reduction(atom: &Expr, p: &P, q: &P, u: &P, c: &Rat) -> Option<(P, Expr)> {
    let shift = p.coeff(1).checked_div(&q.coeff(1)).ok()?;
    if p.checked_sub(&q.checked_scale(&shift).ok()?).ok()? != *u {
        return None;
    }
    let constant = shift.checked_add(c).ok()?.neg_val();
    Some((
        P::from_coeffs(vec![constant, Rat::one(), Rat::one()]).ok()?,
        atom.clone(),
    ))
}

fn frac_power_no_solution(problem: &Expr, shape: &S) -> Option<KernelOutcome> {
    let S::FracPower { m, n, a, c, .. } = shape else {
        return None;
    };
    let rhs = c.neg_val().checked_div(a).ok()?;
    if !rhs.is_negative() || (!m.is_multiple_of(2) && !n.is_multiple_of(2)) {
        return None;
    }
    let mut out = kernels::outcome(
        problem.clone(),
        Obligation::NoSolutionProof,
        Some(Answer::NoSolution {
            base_set: crate::ast::BaseSet::Real,
        }),
        vec![],
    );
    let mut guards = BTreeSet::new();
    functions_domain::collect_domain(problem, &mut guards);
    out.guards = guards.into_iter().collect();
    Some(out)
}
