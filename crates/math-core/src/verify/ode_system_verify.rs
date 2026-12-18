//! Independent 2x2 linear ODE system certificate.

use std::collections::BTreeMap;

use crate::ast::{Answer, Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};

use super::domain_check::substitute_expr;
use super::obligations::VerificationContext;
use super::ode_step_support::{add, mul, neg};
use super::{complex_verify_core as exact, diff, eval, trig_equiv};
use crate::ast::{BaseSet, FuncKind, MathConst, OdeStepKind};

type Check = Result<Confidence, VerifyFailure>;

struct SystemShape {
    matrix: [(Expr, Expr); 2],
    dependent: [SymbolId; 2],
    independent: SymbolId,
    conditions: Vec<(usize, Expr)>,
}

/// Entry point for `Obligation::OdeSystemCheck`.
pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Check {
    let Some(Answer::SystemSolution {
        assignments,
        free_vars,
        ..
    }) = ctx.answer
    else {
        return Err(VerifyFailure::OdeMismatch);
    };
    let shape = shape(ctx.original_problem)?;
    if ctx.active_domain.base_set != BaseSet::Real || assignments.len() != 2 {
        return Err(VerifyFailure::OdeMismatch);
    }
    let general = shape.conditions.is_empty();
    let constants = [SymbolId::new("C1"), SymbolId::new("C2")];
    if (general && free_vars != &constants) || (!general && !free_vars.is_empty()) {
        return Err(VerifyFailure::OdeMismatch);
    }
    let expected = Expr::system(solution_items(&shape, assignments));
    if !super::chain_equiv::chain_equiv(&step.after, &expected) {
        return Err(VerifyFailure::OdeMismatch);
    }
    check_family(&shape, &expected, general)
}

fn check_family(shape: &SystemShape, assignments: &Expr, general: bool) -> Check {
    let bad = VerifyFailure::OdeMismatch;
    let Expr::System(rows) = assignments else {
        return Err(bad);
    };
    let [x, y] = rows.as_slice() else {
        return Err(bad);
    };
    let values = [
        rhs(x, shape.dependent[0].as_str()).ok_or(bad.clone())?,
        rhs(y, shape.dependent[1].as_str()).ok_or(bad.clone())?,
    ];
    if values
        .iter()
        .any(|e| e.node_count() > 512 || !mode_expr(e, &shape.independent, general))
    {
        return Err(bad);
    }
    if general && independent_modes(shape, values) != Some(true) {
        return Err(bad);
    }
    for (row, (a, b)) in shape.matrix.iter().enumerate() {
        let derivative = diff::differentiate(values[row], &shape.independent)
            .map_err(|_| VerifyFailure::OdeMismatch)?;
        let rhs = Expr::add(vec![
            Expr::mul(vec![a.clone(), values[0].clone()]),
            Expr::mul(vec![b.clone(), values[1].clone()]),
        ]);
        let residual = Expr::add(vec![derivative, Expr::mul(vec![Expr::int(-1), rhs])]);
        if !trig_equiv::equivalent(&residual, &Expr::int(0)) {
            return Err(VerifyFailure::OdeMismatch);
        }
    }
    if general {
        return Ok(Confidence::Proved);
    }
    for (index, claimed) in &shape.conditions {
        let value = at_origin(values[*index], &shape.independent);
        if !exact::equivalent(&value, claimed) {
            return Err(VerifyFailure::OdeIvpMismatch);
        }
    }
    Ok(Confidence::Proved)
}

fn solution_items(shape: &SystemShape, assignments: &BTreeMap<SymbolId, Expr>) -> Vec<Expr> {
    shape
        .dependent
        .iter()
        .filter_map(|name| {
            assignments
                .get(name)
                .map(|value| Expr::rel(RelOp::Eq, Expr::Symbol(name.clone()), value.clone()))
        })
        .collect()
}

fn shape(problem: &Expr) -> Result<SystemShape, VerifyFailure> {
    let Expr::System(items) = problem else {
        return Err(VerifyFailure::OdeMismatch);
    };
    let mut rows = Vec::new();
    let mut conditions = Vec::new();
    let mut independent = None;
    for item in items {
        let Expr::Rel(RelOp::Eq, left, right) = item else {
            return Err(VerifyFailure::OdeMismatch);
        };
        if let Expr::Deriv { body, var, order } = left.as_ref()
            && *order == 1
            && let Expr::Symbol(dependent) = body.as_ref()
        {
            let var = var.clone().unwrap_or_else(|| SymbolId::new("t"));
            if independent.as_ref().is_some_and(|current| current != &var) {
                return Err(VerifyFailure::OdeMismatch);
            }
            independent = Some(var);
            rows.push((dependent.clone(), right.as_ref().clone()));
            continue;
        }
        if let Expr::FuncCall { name, order, args } = left.as_ref()
            && *order == 0
            && args.len() == 1
            && eval::equivalent(&args[0], &Expr::int(0))
        {
            conditions.push((name.clone(), right.as_ref().clone()));
            continue;
        }
        return Err(VerifyFailure::OdeMismatch);
    }
    if rows.len() != 2 {
        return Err(VerifyFailure::OdeMismatch);
    }
    let independent = independent.ok_or(VerifyFailure::OdeMismatch)?;
    let mut dependent = [rows[0].0.clone(), rows[1].0.clone()];
    let mut rhs = [rows[0].1.clone(), rows[1].1.clone()];
    if dependent[1] < dependent[0] {
        dependent.swap(0, 1);
        rhs.swap(0, 1);
    }
    checked_shape(problem, dependent, independent, &rhs, conditions)
}

fn checked_shape(
    problem: &Expr,
    dependent: [SymbolId; 2],
    independent: SymbolId,
    rhs: &[Expr; 2],
    conditions: Vec<(SymbolId, Expr)>,
) -> Result<SystemShape, VerifyFailure> {
    let matrix = coefficients(rhs, &dependent)?;
    let conditions = conditions
        .into_iter()
        .map(|(name, value)| {
            dependent
                .iter()
                .position(|item| *item == name)
                .map(|index| (index, value))
                .ok_or(VerifyFailure::OdeIvpMismatch)
        })
        .collect::<Result<Vec<_>, _>>()?;
    if dependent[0] == dependent[1]
        || dependent.contains(&independent)
        || ["C1", "C2", "λ", "v1", "v2", "λ1", "λ2"]
            .iter()
            .any(|name| problem.free_symbols().contains(&SymbolId::new(*name)))
    {
        return Err(VerifyFailure::OdeMismatch);
    }
    if !conditions.is_empty()
        && (conditions.len() != 2
            || conditions[0].0 == conditions[1].0
            || conditions
                .iter()
                .any(|(_, v)| exact::real_value(v).is_none()))
    {
        return Err(VerifyFailure::OdeIvpMismatch);
    }
    Ok(SystemShape {
        matrix,
        dependent,
        independent,
        conditions,
    })
}

fn coefficients(
    rhs: &[Expr; 2],
    dependent: &[SymbolId; 2],
) -> Result<[(Expr, Expr); 2], VerifyFailure> {
    let row = |expr: &Expr| {
        if !polynomial(expr) {
            return Err(VerifyFailure::OdeMismatch);
        }
        let coeff = |n: i64| {
            let x = substitute_expr(expr, &dependent[0], &Expr::int(n));
            substitute_expr(&x, &dependent[1], &Expr::int(1 - n))
        };
        let (a, b) = (coeff(1), coeff(0));
        let rebuilt = add(vec![
            mul(vec![a.clone(), Expr::Symbol(dependent[0].clone())]),
            mul(vec![b.clone(), Expr::Symbol(dependent[1].clone())]),
        ]);
        if exact::real_value(&a).is_none()
            || exact::real_value(&b).is_none()
            || !eval::equivalent(expr, &rebuilt)
        {
            return Err(VerifyFailure::OdeMismatch);
        }
        Ok((a, b))
    };
    Ok([row(&rhs[0])?, row(&rhs[1])?])
}

fn polynomial(e: &Expr) -> bool {
    match e {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(v) | Expr::Mul(v) => v.iter().all(polynomial),
        Expr::Pow(base, power) => {
            polynomial(base)
                && super::m4_support::int_value(power).is_some_and(|n| (1..=4).contains(&n))
        }
        _ => false,
    }
}

// Modes must be entire in time and affine in the two free constants.
fn mode_expr(e: &Expr, t: &SymbolId, constants: bool) -> bool {
    match e {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Symbol(s) => s == t || (constants && matches!(s.as_str(), "C1" | "C2")),
        Expr::Add(v) => v.iter().all(|e| mode_expr(e, t, constants)),
        Expr::Mul(v) => {
            v.iter().all(|e| mode_expr(e, t, constants))
                && v.iter()
                    .filter(|e| e.free_symbols().iter().any(|s| s != t))
                    .count()
                    <= 1
        }
        Expr::Pow(base, power) if **base == Expr::constant(MathConst::E) => {
            mode_expr(power, t, false)
        }
        Expr::Func(FuncKind::Sin | FuncKind::Cos, v) => v.len() == 1 && mode_expr(&v[0], t, false),
        Expr::Func(FuncKind::Sqrt, _) => exact::real_value(e).is_some(),
        _ => false,
    }
}

fn independent_modes(shape: &SystemShape, values: [&Expr; 2]) -> Option<bool> {
    let column = |x: i64, y: i64| -> Option<_> {
        let at = |value: &Expr| {
            let v = at_origin(value, &shape.independent);
            let v = substitute_expr(&v, &SymbolId::new("C1"), &Expr::int(x));
            exact::real_value(&substitute_expr(&v, &SymbolId::new("C2"), &Expr::int(y)))
        };
        Some((at(values[0])?, at(values[1])?))
    };
    let (a, b) = column(1, 0)?;
    let (c, d) = column(0, 1)?;
    let (x, y) = column(0, 0)?;
    let det = a
        .checked_sub(&x)
        .ok()?
        .checked_mul(&d.checked_sub(&y).ok()?)
        .ok()?
        .checked_sub(
            &b.checked_sub(&y)
                .ok()?
                .checked_mul(&c.checked_sub(&x).ok()?)
                .ok()?,
        )
        .ok()?;
    Some(!det.is_zero())
}

fn rhs<'a>(eq: &'a Expr, name: &str) -> Option<&'a Expr> {
    let Expr::Rel(RelOp::Eq, left, right) = eq else {
        return None;
    };
    (**left == Expr::sym(name)).then_some(right)
}

pub(super) fn spectral(
    ctx: &VerificationContext<'_>,
    step: &Step,
    dependent: &SymbolId,
    independent: &SymbolId,
    kind: &OdeStepKind,
) -> Check {
    let s = shape(ctx.original_problem)?;
    if ctx.active_domain.base_set != BaseSet::Real
        || &s.dependent[0] != dependent
        || &s.independent != independent
    {
        return Err(VerifyFailure::OdeMismatch);
    }
    let valid = match kind {
        OdeStepKind::SystemCharacteristic => {
            step.before == *ctx.original_problem && characteristic(&s, &step.after)
        }
        OdeStepKind::SystemModes => {
            characteristic(&s, &step.before) && modes(&s, &step.after) == Some(true)
        }
        OdeStepKind::SystemGeneral if modes(&s, &step.before) == Some(true) => {
            return check_family(&s, &step.after, true);
        }
        _ => false,
    };
    valid
        .then_some(Confidence::Proved)
        .ok_or(VerifyFailure::OdeMismatch)
}

fn characteristic(s: &SystemShape, after: &Expr) -> bool {
    let Expr::Rel(RelOp::Eq, p, q) = after else {
        return false;
    };
    let [(a, b), (c, d)] = s.matrix.clone();
    let lambda = Expr::sym("λ");
    let det = add(vec![
        mul(vec![
            add(vec![a, neg(lambda.clone())]),
            add(vec![d, neg(lambda)]),
        ]),
        neg(mul(vec![b, c])),
    ]);
    **q == Expr::int(0) && polynomial(p) && eval::equivalent(p, &det)
}

fn modes(s: &SystemShape, after: &Expr) -> Option<bool> {
    let Expr::System(items) = after else {
        return None;
    };
    let [l1, v1, l2, v2] = items.as_slice() else {
        return None;
    };
    let first = exact::split(rhs(l1, "λ1")?)?;
    let second = exact::split(rhs(l2, "λ2")?)?;
    let vector = |value: &Expr| {
        let Expr::Matrix(rows) = value else {
            return None;
        };
        if rows.len() != 2 || rows.iter().any(|r| r.len() != 1) {
            return None;
        }
        Some([exact::split(&rows[0][0])?, exact::split(&rows[1][0])?])
    };
    let v = vector(rhs(v1, "v1")?)?;
    let w = vector(rhs(v2, "v2")?)?;
    if v[0].mul(&w[1])? == v[1].mul(&w[0])? {
        return Some(false);
    }
    let [(a, b), (c, d)] = &s.matrix;
    let (a, b, c, d) = (
        exact::split(a)?,
        exact::split(b)?,
        exact::split(c)?,
        exact::split(d)?,
    );
    let jordan = first == second && (a != d || !b.is_zero() || !c.is_zero());
    for (i, (a, b)) in [(a, b), (c, d)].iter().enumerate() {
        if a.mul(&v[0])?.add(&b.mul(&v[1])?)? != first.mul(&v[i])? {
            return Some(false);
        }
        let mut target = second.mul(&w[i])?;
        if jordan {
            target = target.add(&v[i])?;
        }
        if a.mul(&w[0])?.add(&b.mul(&w[1])?)? != target {
            return Some(false);
        }
    }
    Some(true)
}
fn at_origin(value: &Expr, t: &SymbolId) -> Expr {
    match value {
        Expr::Add(v) => add(v.iter().map(|e| at_origin(e, t)).collect()),
        Expr::Mul(v) => mul(v.iter().map(|e| at_origin(e, t)).collect()),
        Expr::Pow(b, p)
            if **b == Expr::constant(MathConst::E) && exact::is_zero(&at_origin(p, t)) =>
        {
            Expr::int(1)
        }
        Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), args)
            if args.len() == 1 && exact::is_zero(&at_origin(&args[0], t)) =>
        {
            Expr::int(i64::from(*k == FuncKind::Cos))
        }
        _ => substitute_expr(value, t, &Expr::int(0)),
    }
}
