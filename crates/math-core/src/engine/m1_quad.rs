//! Textbook M1 quadratic phase dispatch, normalization and rational factoring.

use crate::ast::{
    Answer, Confidence, Expr, MethodId, Obligation, PhaseId, RelOp, RuleId, Step, StepDetail,
    StepKind, SymbolId, Unsupported,
};
use crate::num::Rat;

use super::kernels::{KernelOutcome, KernelStep};
use super::m1_quad_forms;
use super::m1_quad_steps;
use super::plan;
use super::poly_extract::{self, rat_expr};

pub(super) type Coeffs = (Rat, Rat, Rat);

pub(crate) fn is_quadratic(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::QuadraticFactoring
            | MethodId::QuadraticFormula
            | MethodId::QuadraticVieta
            | MethodId::QuadraticCompletingSquare
    )
}

pub(crate) fn candidates(rational: bool) -> Vec<MethodId> {
    if rational {
        vec![
            MethodId::QuadraticFactoring,
            MethodId::QuadraticFormula,
            MethodId::QuadraticVieta,
            MethodId::QuadraticCompletingSquare,
        ]
    } else {
        vec![
            MethodId::QuadraticFormula,
            MethodId::QuadraticCompletingSquare,
        ]
    }
}

pub(crate) fn phase(
    phase: PhaseId,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
    allow_complex: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    if a.is_zero() {
        return Ok(None);
    }
    let cleared = matches!(
        method,
        MethodId::QuadraticFactoring | MethodId::QuadraticFormula
    )
    .then(|| m1_quad_steps::clear_rational_coeffs(&a, &b, &c))
    .flatten();
    let (lcd, (a, b, c)) = match cleared {
        Some((lcd, scaled)) => (Some(lcd), scaled),
        None => (None, (a, b, c)),
    };
    match phase {
        PhaseId::NormalizeStandardForm => normalize(method, current, var, lcd, &a, &b, &c),
        PhaseId::FactorQuadratic if method == MethodId::QuadraticFactoring => {
            factor(current, var, &a, &b, &c)
        }
        PhaseId::ZeroProductSplit if method == MethodId::QuadraticFactoring => {
            m1_quad_steps::zero_product(current, var, &a, &b, &c)
        }
        PhaseId::IdentifyCoeffs => m1_quad_steps::identify(method, current, problem, &a, &b, &c),
        PhaseId::ComputeDiscriminant if method == MethodId::QuadraticFormula => {
            m1_quad_steps::discriminant(current, problem, &a, &b, &c)
        }
        PhaseId::ApplyQuadraticFormula if method == MethodId::QuadraticFormula => {
            m1_quad_steps::formula(current, problem, var, &a, &b, &c)
        }
        PhaseId::ApplyVieta if method == MethodId::QuadraticVieta => {
            m1_quad_forms::vieta(current, problem, var, &a, &b, &c)
        }
        PhaseId::CompleteSquare if method == MethodId::QuadraticCompletingSquare => {
            m1_quad_forms::complete(current, var, &a, &b, &c)
        }
        PhaseId::SolveLinearFactors if method == MethodId::QuadraticCompletingSquare => {
            m1_quad_forms::complete_solve(current, problem, var, &a, &b, &c, allow_complex)
        }
        _ => Ok(None),
    }
}

pub(super) fn step(
    rule: &'static str,
    after: Expr,
    kind: StepKind,
    obligation: Obligation,
    args: Vec<Expr>,
    detail: Option<crate::ast::StepDetail>,
) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args,
        kind,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

pub(super) fn one(step: KernelStep, answer: Option<Answer>) -> KernelOutcome {
    KernelOutcome {
        step,
        answer,
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }
}

fn chained(mut steps: Vec<KernelStep>) -> Option<KernelOutcome> {
    if steps.is_empty() {
        return None;
    }
    let first = steps.remove(0);
    Some(KernelOutcome {
        step: first,
        answer: None,
        guards: Vec::new(),
        extra_steps: steps.into_iter().map(|item| (None, item)).collect(),
    })
}

pub(super) fn div(left: &Rat, right: &Rat) -> Result<Rat, Unsupported> {
    left.checked_div(right).map_err(poly_extract::num_error)
}

fn standard_form(var: &SymbolId, a: &Rat, b: &Rat, c: &Rat) -> Expr {
    let mut terms = vec![term(var, 2, a)];
    if !b.is_zero() {
        terms.push(term(var, 1, b));
    }
    if !c.is_zero() {
        terms.push(rat_expr(c));
    }
    Expr::add(terms)
}

fn term(var: &SymbolId, degree: i64, coefficient: &Rat) -> Expr {
    let power = if degree == 1 {
        Expr::Symbol(var.clone())
    } else {
        Expr::pow(Expr::Symbol(var.clone()), Expr::int(degree))
    };
    if coefficient.is_one() {
        power
    } else {
        Expr::mul(vec![rat_expr(coefficient), power])
    }
}

pub(super) fn monic(a: &Rat, b: &Rat, c: &Rat) -> Result<Coeffs, Unsupported> {
    if a.is_one() {
        return Ok((Rat::one(), b.clone(), c.clone()));
    }
    Ok((Rat::one(), div(b, a)?, div(c, a)?))
}

fn normalize(
    method: MethodId,
    current: &Expr,
    var: &SymbolId,
    lcd: Option<i64>,
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let scale = matches!(
        method,
        MethodId::QuadraticVieta | MethodId::QuadraticCompletingSquare
    ) && !a.is_one();
    let (_, nb, nc) = monic(a, b, c)?;
    let standard = Expr::rel(RelOp::Eq, standard_form(var, a, b, c), Expr::int(0));
    let display = crate::display_ast::expr_to_display;
    let mut steps = Vec::new();
    let surd_factor =
        super::surd_scale::scaled_equation_coeffs(current, var)?.and_then(|(_, factor)| factor);
    if display(current) != display(&standard) {
        let (rule, obligation, args) = match (surd_factor, lcd) {
            (Some(factor), _) => (
                "kernel_clear_denominators",
                Obligation::EqScale { factor },
                Vec::new(),
            ),
            (None, Some(factor)) => (
                "linear_clear_denominators",
                Obligation::EqScale {
                    factor: Expr::int(factor),
                },
                vec![Expr::int(factor)],
            ),
            (None, None) => ("quad_standard_form", Obligation::EqAddSub, Vec::new()),
        };
        steps.push(step(
            rule,
            standard.clone(),
            StepKind::Transform,
            obligation,
            args,
            None,
        ));
    }
    if scale {
        let after = Expr::rel(
            RelOp::Eq,
            standard_form(var, &Rat::one(), &nb, &nc),
            Expr::int(0),
        );
        if display(&after) != display(&standard) {
            steps.push(step(
                "divide_leading_coeff",
                after,
                StepKind::Transform,
                Obligation::EqScale {
                    factor: rat_expr(a),
                },
                vec![rat_expr(a)],
                None,
            ));
        }
    }
    Ok(chained(steps))
}

fn factor(
    current: &Expr,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(roots) = rational_roots(a, b, c)? else {
        return Ok(None);
    };
    let after = Expr::rel(
        RelOp::Eq,
        m1_quad_forms::factored(var, a, &roots),
        Expr::int(0),
    );
    if crate::display_ast::expr_to_display(&after) == crate::display_ast::expr_to_display(current) {
        return Ok(None);
    }
    let mut kernel = step(
        "quad_factor_rational",
        after.clone(),
        StepKind::Transform,
        Obligation::EqAddSub,
        roots.iter().map(|(root, _)| rat_expr(root)).collect(),
        None,
    );
    kernel.substeps = factor_substeps(current, var, a, b, c, &roots, &after).unwrap_or_default();
    Ok(Some(one(kernel, None)))
}

/// Builds split/group/factor substeps for a trinomial with integer factors.
fn factor_substeps(
    current: &Expr,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
    roots: &[(Rat, u8)],
    after: &Expr,
) -> Option<Vec<Step>> {
    if b.is_zero() || c.is_zero() {
        return None;
    }
    let expanded_roots: Vec<(Rat, u8)> = match roots {
        [(r, 2)] => vec![(r.clone(), 1), (r.clone(), 1)],
        [r1, r2] => vec![r1.clone(), r2.clone()],
        _ => return None,
    };
    if !a.is_integer() || !b.is_integer() || !c.is_integer() {
        return None;
    }
    let plan = factor_split_plan(a, &expanded_roots)?;
    let (scale, ordered_roots, p, q) = (plan.scale, plan.roots, plan.p, plan.q);
    let split = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            term(var, 2, a),
            term(var, 1, &p),
            term(var, 1, &q),
            rat_expr(c),
        ]),
        Expr::int(0),
    );
    if same_display(current, &split) {
        return None;
    }
    let ac = a.checked_mul(c).ok()?;
    let ac_expr = rat_expr(&ac);
    let pq_expr = Expr::mul(vec![rat_expr(&p), rat_expr(&q)]);
    let mut split_lines = vec![m1_quad_steps::calc_line(
        None,
        vec![Expr::add(vec![rat_expr(&p), rat_expr(&q)]), rat_expr(b)],
    )];
    if !same_display(&pq_expr, &ac_expr) {
        split_lines.push(m1_quad_steps::calc_line(None, vec![pq_expr, ac_expr]));
    } else {
        let a_times_c = Expr::mul(vec![rat_expr(a), rat_expr(c)]);
        if !same_display(&a_times_c, &ac_expr) {
            split_lines.push(m1_quad_steps::calc_line(None, vec![a_times_c, ac_expr]));
        }
    }
    let split_detail = StepDetail::Calculations(split_lines);
    let (first, second) = factor_grouping(var, &ordered_roots, &scale)?;
    let grouped = Expr::rel(RelOp::Eq, Expr::add(vec![first, second]), Expr::int(0));
    if same_display(&split, &grouped) || same_display(&grouped, after) {
        return None;
    }
    Some(vec![
        transform_step(
            "quad_factor_split",
            current.clone(),
            split.clone(),
            Some(split_detail),
        ),
        transform_step("quad_factor_group", split, grouped.clone(), None),
        transform_step("quad_factor_common", grouped, after.clone(), None),
    ])
}

struct SplitPlan {
    scale: Rat,
    roots: Vec<(Rat, u8)>,
    p: Rat,
    q: Rat,
}

fn factor_split_plan(a: &Rat, roots: &[(Rat, u8)]) -> Option<SplitPlan> {
    let (root1, m1) = roots.first()?;
    let (root2, m2) = roots.get(1)?;
    let denominator = Rat::from_int(root1.denom())
        .checked_mul(&Rat::from_int(root2.denom()))
        .ok()?;
    let scale = a.checked_div(&denominator).ok()?;
    if !scale.is_integer() {
        return None;
    }
    let p = scale
        .checked_mul(&Rat::from_int(root2.denom()))
        .ok()?
        .checked_mul(&Rat::from_int(root1.numer()))
        .ok()?
        .neg_val();
    let q = scale
        .checked_mul(&Rat::from_int(root2.numer()))
        .ok()?
        .checked_mul(&Rat::from_int(root1.denom()))
        .ok()?
        .neg_val();
    // Match display_ast's positive-before-negative linear term order so grouping mirrors the split.
    if p.is_negative() && q.is_positive() {
        Some(SplitPlan {
            scale,
            roots: vec![(root2.clone(), *m2), (root1.clone(), *m1)],
            p: q,
            q: p,
        })
    } else {
        Some(SplitPlan {
            scale,
            roots: vec![(root1.clone(), *m1), (root2.clone(), *m2)],
            p,
            q,
        })
    }
}

fn factor_grouping(var: &SymbolId, roots: &[(Rat, u8)], scale: &Rat) -> Option<(Expr, Expr)> {
    let (root1, _) = roots.first()?;
    let (root2, _) = roots.get(1)?;
    let factor = integer_linear(var, root1);
    let first_coefficient = scale.checked_mul(&Rat::from_int(root2.denom())).ok()?;
    let first = Expr::mul(vec![
        rat_expr(&first_coefficient),
        Expr::Symbol(var.clone()),
        factor.clone(),
    ]);
    let second_coefficient = scale
        .checked_mul(&Rat::from_int(root2.numer()))
        .ok()?
        .neg_val();
    let second = Expr::mul(vec![rat_expr(&second_coefficient), factor]);
    Some((first, second))
}

fn transform_step(
    rule: &'static str,
    before: Expr,
    after: Expr,
    detail: Option<StepDetail>,
) -> Step {
    let step = Step::transform(
        RuleId::new(rule),
        before,
        after,
        Obligation::EqAddSub,
        Confidence::Proved,
        Vec::new(),
    );
    match detail {
        Some(detail) => step.with_detail(detail),
        None => step,
    }
}

fn same_display(left: &Expr, right: &Expr) -> bool {
    crate::display_ast::expr_to_display(left) == crate::display_ast::expr_to_display(right)
}

pub(super) fn integer_linear(var: &SymbolId, root: &Rat) -> Expr {
    let lead = if root.denom().is_one() {
        Expr::Symbol(var.clone())
    } else {
        Expr::mul(vec![Expr::Int(root.denom()), Expr::Symbol(var.clone())])
    };
    let constant = root.numer().neg_val();
    if constant.is_zero() {
        lead
    } else {
        Expr::add(vec![lead, Expr::Int(constant)])
    }
}

pub(super) fn rational_roots(
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<Vec<(Rat, u8)>>, Unsupported> {
    let discriminant = plan::discriminant(a, b, c)?;
    if discriminant.is_negative() {
        return Ok(None);
    }
    let Some(root) = discriminant
        .checked_exact_sqrt()
        .map_err(poly_extract::num_error)?
    else {
        return Ok(None);
    };
    Ok(Some(plan::rational_roots(a, b, &root)?))
}
