//! First integrals after separation, a linear change of variable or y/x.
use super::super::kernels::KernelOutcome;
use super::super::m4_ode_support::{kernel, wrap};
use super::super::{functions_domain, ode, ode_first, ode_ivp, ode_ivp_solve};
use super::primitives::{div, log, neg, primitive};
use crate::ast::{
    Answer, BaseSet, Completeness, Constraint, Expr, FuncKind, Obligation, OdeForm, OdeStepKind,
    RelOp, SymbolId,
};
use crate::canon::{canon, canon_expand};
use crate::num::Rat;
use ode::OdeProblem;

struct Reduced {
    rule: &'static str,
    argument: Expr,
    h: Expr,
    f: Expr,
    left: Expr,
    right: Expr,
}

fn eq(a: Expr, b: Expr) -> Expr {
    Expr::rel(RelOp::Eq, a, b)
}

fn separable(prob: &OdeProblem, a: &Expr, b: &Expr) -> Option<Reduced> {
    let (x, y) = (&prob.independent, &prob.dependent);
    let (ax, ay) = ode_first::separate(a, x, y)?;
    let (bx, by) = polynomial_product(b, x, y)
        .or_else(|| ode_first::separate(b, x, y))
        .or_else(|| ode_first::separate(b, y, x).map(|(by, bx)| (bx, by)))?;
    let bx = neg(bx);
    let left = primitive(&ay, &by, y)?;
    let h = match canon(&by).ok()? {
        Expr::Pow(base, k) if *k == Expr::int(-1) => Expr::mul(vec![ay, *base]),
        _ => div(ay, by),
    };
    let right = primitive(&bx, &ax, x)?;
    Some(Reduced {
        rule: "ode_sep_separate",
        argument: Expr::Symbol(y.clone()),
        h: canon(&h).ok()?,
        f: canon(&div(bx, ax)).ok()?,
        left,
        right,
    })
}

fn affine(prob: &OdeProblem, slope: &Expr) -> Option<Reduced> {
    let (x, y) = (&prob.independent, &prob.dependent);
    let z = match slope {
        Expr::Pow(base, _) => base.as_ref(),
        Expr::Func(FuncKind::Cos, args) if args.len() == 1 => &args[0],
        _ => return None,
    };
    let (a, t) = ode::split_linear(z, &Expr::Symbol(x.clone()))?;
    let (b, c) = ode::split_linear(&t, &Expr::Symbol(y.clone()))?;
    let (a, b) = (ode::rat(&a)?, ode::rat(&b)?);
    if a.is_zero() || b.is_zero() || ode::rat(&c).is_none() {
        return None;
    }
    let u = SymbolId::new("u");
    let v = Expr::Symbol(u.clone());
    let az = ode::number(&a);
    let bz = ode::number(&b);
    let left = match slope {
        Expr::Pow(_, n) if ode::rat(n)? == Rat::from_i64(-1) => {
            let den = Expr::add(vec![Expr::mul(vec![az.clone(), v.clone()]), bz.clone()]);
            primitive(&v, &den, &u)?
        }
        Expr::Pow(_, n) if ode::rat(n)? == Rat::from_i64(2) => {
            let den = Expr::add(vec![
                az.clone(),
                Expr::mul(vec![bz.clone(), Expr::pow(v, Expr::int(2))]),
            ]);
            primitive(&Expr::int(1), &den, &u)?
        }
        Expr::Func(FuncKind::Cos, _) if a.abs() == b.abs() => {
            let den = Expr::add(vec![
                az.clone(),
                Expr::mul(vec![bz.clone(), Expr::func(FuncKind::Cos, vec![v.clone()])]),
            ]);
            div(Expr::func(FuncKind::Sin, vec![v]), den)
        }
        _ => return None,
    };
    let h = div(
        Expr::int(1),
        Expr::add(vec![az, Expr::mul(vec![bz, slope.clone()])]),
    );
    Some(Reduced {
        rule: "int_substitution",
        argument: z.clone(),
        h: canon(&h).ok()?,
        f: Expr::int(1),
        left: canon(&ode::substitute(&left, &u, z)).ok()?,
        right: Expr::Symbol(x.clone()),
    })
}

// Degrees under (x,y) -> (kx,ky) with k positive.
fn degree(e: &Expr) -> Option<i64> {
    match e {
        Expr::Symbol(_) => Some(1),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) => Some(0),
        Expr::Mul(items) => items
            .iter()
            .try_fold(0i64, |sum, item| sum.checked_add(degree(item)?)),
        Expr::Add(items) => {
            let d = degree(items.first()?)?;
            items
                .iter()
                .skip(1)
                .all(|i| degree(i) == Some(d))
                .then_some(d)
        }
        Expr::Pow(b, n) => {
            let d = degree(b)?;
            if d == 0 && degree(n) == Some(0) {
                return Some(0);
            }
            let r = ode::rat(n)?;
            if !r.is_integer() {
                return None;
            }
            d.checked_mul(r.numer().to_i64()?)
        }
        _ => None,
    }
}

fn homogeneous(prob: &OdeProblem, a: &Expr, b: &Expr) -> Option<Reduced> {
    if degree(a)? != degree(b)? {
        return None;
    }
    let (x, y) = (&prob.independent, &prob.dependent);
    let u = SymbolId::new("u");
    let unit = |e: &Expr| {
        ode::substitute(
            &ode::substitute(e, x, &Expr::int(1)),
            y,
            &Expr::Symbol(u.clone()),
        )
    };
    let p = canon(&neg(unit(a))).ok()?;
    let q = canon_expand(&Expr::add(vec![
        unit(b),
        Expr::mul(vec![unit(a), Expr::Symbol(u.clone())]),
    ]))
    .ok()?;
    let left = primitive(&p, &q, &u)?;
    let x = Expr::Symbol(x.clone());
    let ratio = div(Expr::Symbol(y.clone()), x.clone());
    let back = |e: &Expr| canon(&ode::substitute(e, &u, &ratio)).ok();
    Some(Reduced {
        rule: "ode_first_homogeneous",
        argument: ratio.clone(),
        h: back(&div(p, q))?,
        f: Expr::pow(x.clone(), Expr::int(-1)),
        left: back(&left)?,
        right: log(x),
    })
}

fn obligation(prob: &OdeProblem, kind: OdeStepKind) -> Obligation {
    Obligation::OdeStep {
        dependent: prob.dependent.clone(),
        independent: prob.independent.clone(),
        kind,
    }
}

fn contradicted(prob: &OdeProblem, a: &Expr, b: &Expr) -> Option<KernelOutcome> {
    let (t, v) = ode_ivp_solve::condition(&prob.conditions, &prob.dependent, 0)?;
    let at = |e: &Expr| {
        canon(&ode::substitute(
            &ode::substitute(e, &prob.independent, &t),
            &prob.dependent,
            &v,
        ))
        .ok()
    };
    let value = at(b)?;
    if !ode::rat(&at(a)?)?.is_zero() || ode::rat(&value)?.is_zero() {
        return None;
    }
    let contradiction = eq(value, Expr::int(0));
    let step = kernel(
        "ode_apply_ivp",
        Expr::system(vec![
            contradiction.clone(),
            prob.conditions.first()?.clone(),
        ]),
        obligation(prob, OdeStepKind::InitialPoint),
    );
    let last = kernel(
        "system_no_solution",
        contradiction,
        Obligation::NoSolutionProof,
    );
    Some(KernelOutcome {
        step,
        extra_steps: vec![(last.rule, last)],
        answer: Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }),
        guards: Vec::new(),
    })
}

pub(super) fn reduce(prob: &OdeProblem) -> Option<KernelOutcome> {
    if prob.order != 1
        || prob.equation.node_count() > 128
        || prob.conditions.len() > 1
        || prob.separated_integrals.is_some()
    {
        return None;
    }
    let (x, y) = (&prob.independent, &prob.dependent);
    if x == y
        || prob
            .equation
            .free_symbols()
            .iter()
            .any(|name| (name != x && name != y) || name == &ode_ivp::constant())
    {
        return None;
    }
    let (a, b) = ode::derivative_form(&prob.equation, y, x, 1)?;
    if let Some(result) = contradicted(prob, &a, &b) {
        return Some(result);
    }
    let slope = canon(&div(neg(b.clone()), a.clone())).ok()?;
    let reduced = separable(prob, &a, &b)
        .or_else(|| affine(prob, &slope))
        .or_else(|| homogeneous(prob, &a, &b))?;
    trace(prob, reduced, a, None)
}

fn polynomial_product(e: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Expr, Expr)> {
    use crate::poly::multivar::MultiPoly;
    let p = MultiPoly::from_expr(e).ok()??;
    let coeffs = p.coeffs_in(x);
    let q = coeffs.get(&0)?;
    if q.degree_in(y) == 0 || q.terms().len() < 2 || coeffs.len() < 2 {
        return None;
    }
    let quotient = p.exact_div(q).ok()??;
    (quotient.degree_in(y) == 0).then(|| (quotient.to_expr(), q.to_expr()))
}

pub(super) fn regular(p: &OdeProblem) -> Option<KernelOutcome> {
    if p.order != 1 || !p.conditions.is_empty() || p.equation.node_count() > 96 {
        return None;
    }
    let (x, y) = (&p.independent, &p.dependent);
    let (a, b) = ode::derivative_form(&p.equation, y, x, 1)?;
    if let Some(out) = quotient::solve(p) {
        return Some(out);
    }
    if let Some((r, roots)) = cubic::reduce(p, &a, &b) {
        let regular = r.argument.clone();
        let mut out = trace(p, r, a, None)?;
        out.guards.push(Constraint::NonZero(regular));
        let Some(Answer::Ode(s)) = &mut out.answer else {
            return None;
        };
        s.singular_solutions = roots;
        return Some(out);
    }
    let yy = Expr::Symbol(y.clone());
    let poly = polynomial_product(&b, x, y);
    let reciprocal = |v: &Expr| matches!(v,Expr::Pow(base,k) if **k==Expr::int(-1)&&base.free_symbols().contains(y));
    if !matches!(&b,Expr::Mul(items) if items.iter().any(reciprocal))
        && poly.is_none()
        && !matches!(&b,Expr::Mul(items) if items.iter().any(|e|matches!(e,Expr::Add(_) if e.free_symbols().contains(y))))
    {
        return None;
    }
    let r = separable(p, &a, &b)?;
    let mut out = trace(p, r, a, None)?;
    if let Some((_, q)) = poly
        && let Some((k, c)) = ode::split_linear(&q, &yy)
        && let (Some(k), Some(c)) = (ode::rat(&k), ode::rat(&c))
        && let Some(Answer::Ode(s)) = &mut out.answer
    {
        s.singular_solutions
            .push(ode::number(&c.neg_val().checked_div(&k).ok()?));
    }
    Some(out)
}
#[path = "ode_cubic.rs"]
mod cubic;
#[path = "ode_quotient.rs"]
mod quotient;

pub(super) fn exponential(prob: &OdeProblem) -> Option<KernelOutcome> {
    if prob.equation.node_count() > 128
        || !prob.conditions.is_empty()
        || prob.separated_integrals.is_some()
        || prob.equation.free_symbols().contains(&ode_ivp::constant())
    {
        return None;
    }
    let (x, y) = (&prob.independent, &prob.dependent);
    let (a, b) = ode::derivative_form(&prob.equation, y, x, 1)?;
    if !a.free_symbols().contains(y) {
        return None;
    }
    let r = separable(prob, &a, &b)?;
    let Expr::Pow(base, exponent) = &r.h else {
        return None;
    };
    if **base != Expr::Const(crate::ast::MathConst::E) {
        return None;
    }
    let k = ode::number(&super::super::ode_second::linear_slope(exponent, y).ok()??);
    let sum = Expr::add(vec![r.right.clone(), Expr::Symbol(ode_ivp::constant())]);
    let arg = canon(&Expr::mul(vec![k.clone(), sum])).ok()?;
    let rhs = canon(&div(Expr::ln(arg), k)).ok()?;
    trace(prob, r, a, Some(eq(Expr::Symbol(y.clone()), rhs)))
}

fn trace(prob: &OdeProblem, r: Reduced, a: Expr, explicit: Option<Expr>) -> Option<KernelOutcome> {
    let partial = super::super::deriv_rules::differentiate(&r.argument, &prob.dependent)
        .ok()?
        .0;
    let coefficient = canon(&Expr::mul(vec![r.h.clone(), partial])).ok()?;
    let d = Expr::deriv(r.argument, Some(prob.independent.clone()), 1);
    let differentiated = eq(canon(&Expr::mul(vec![r.h.clone(), d])).ok()?, r.f.clone());
    let step = kernel(
        r.rule,
        wrap(prob, differentiated),
        obligation(prob, OdeStepKind::Reduction),
    );
    let c = Expr::Symbol(ode_ivp::constant());
    let integrated = eq(r.left.clone(), Expr::add(vec![r.right.clone(), c.clone()]));
    let mid = kernel(
        "ode_sep_integrate",
        wrap(prob, integrated),
        obligation(prob, OdeStepKind::IntegrateBothSides),
    );
    let potential = canon(&Expr::add(vec![r.left, neg(r.right)])).ok()?;
    let (rule, constant, free) = if prob.conditions.is_empty() {
        ("kernel_verify_answer", c, vec![ode_ivp::constant()])
    } else {
        (
            "ode_apply_ivp",
            initial_constant(prob, &a, &coefficient, &potential)?,
            Vec::new(),
        )
    };
    let (rule, form, relation) = match explicit {
        Some(relation) => ("ode_sep_solve_explicit", OdeForm::Explicit, relation),
        None => (rule, OdeForm::Implicit, eq(potential, constant)),
    };
    let last = kernel(rule, relation.clone(), Obligation::OdeCheck { form });
    let solution = ode_ivp::make_solution(
        prob,
        form,
        relation,
        free,
        Vec::new(),
        Vec::new(),
        Completeness::SoundOnly,
    );
    let guards = domain_guards(
        a,
        coefficient,
        [&prob.equation, &step.after, &mid.after, &solution.relation],
    );
    Some(KernelOutcome {
        step,
        extra_steps: vec![(mid.rule, mid), (last.rule, last)],
        answer: Some(Answer::Ode(solution)),
        guards,
    })
}

fn domain_guards(leading: Expr, reduced: Expr, equations: [&Expr; 4]) -> Vec<Constraint> {
    let mut guards = std::collections::BTreeSet::new();
    for expr in equations {
        functions_domain::collect_domain(expr, &mut guards);
    }
    if !leading.free_symbols().is_empty() {
        guards.insert(Constraint::NonZero(leading));
    }
    // Restrict both differential forms to their regular locus.
    if !reduced.free_symbols().is_empty() && matches!(reduced, Expr::Mul(_) | Expr::Add(_)) {
        guards.insert(Constraint::NonZero(reduced));
    }
    guards.into_iter().map(ode::normalize_guard).collect()
}

fn initial_constant(
    prob: &OdeProblem,
    original: &Expr,
    reduced: &Expr,
    potential: &Expr,
) -> Option<Expr> {
    let (point, v) = ode_ivp_solve::condition(&prob.conditions, &prob.dependent, 0)?;
    let at = |value: &Expr| {
        canon(&ode::substitute(
            &ode::substitute(value, &prob.independent, &point),
            &prob.dependent,
            &v,
        ))
        .ok()
    };
    if ode::is_zero(&at(original)?) || ode::is_zero(&at(reduced)?) {
        return None;
    }
    at(potential)
}
