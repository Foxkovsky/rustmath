//! Completeness licensing for the independent ODE checker.

use crate::ast::{
    Completeness, Constraint, Domain, Expr, FuncKind, MAX_ODE_ORDER, MathConst, OdeForm,
    OdeSolution, SymbolId, VerifyFailure,
};
use crate::poly::multivar::MultiPoly;

use super::ode_verify::{relation_residual, substitute_ode};

pub(super) fn check_completeness(
    equation: &Expr,
    solution: &OdeSolution,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Result<(), VerifyFailure> {
    if solution.completeness != Completeness::Complete {
        return Ok(());
    }
    if completeness_licensed(equation, dependent, independent) {
        Ok(())
    } else {
        Err(VerifyFailure::OdeMismatch)
    }
}

fn completeness_licensed(equation: &Expr, dependent: &SymbolId, independent: &SymbolId) -> bool {
    let order = ode_order(equation, dependent);
    if order == 0 || order > MAX_ODE_ORDER {
        return false;
    }
    let y0 = Expr::sym("#y0");
    let y1 = Expr::sym("#y1");
    let y2 = Expr::sym("#y2");
    let values = [y0, y1, y2];
    let residual = relation_residual(equation);
    let Some(replaced) = substitute_ode(&residual, dependent, &values) else {
        return false;
    };
    let Some(poly) = MultiPoly::from_expr(&replaced).ok().flatten() else {
        return linear_constant_fallback(&replaced, independent, order == 2);
    };
    if !linear_in_dependents(&poly, independent, order == 2) {
        return false;
    }
    if order != 2 {
        return true;
    }
    linear_constant_coefficients(&poly, independent)
}

fn linear_in_dependents(poly: &MultiPoly, independent: &SymbolId, second_order: bool) -> bool {
    let dependent = [
        SymbolId::new("#y0"),
        SymbolId::new("#y1"),
        SymbolId::new("#y2"),
    ];
    for monomial in poly.terms().keys() {
        let total: u32 = dependent
            .iter()
            .map(|name| monomial.get(name).copied().unwrap_or(0))
            .sum();
        if total > 1 {
            return false;
        }
        if !second_order && monomial.contains_key(&dependent[2]) {
            return false;
        }
        let _ = independent;
    }
    true
}

fn linear_constant_coefficients(poly: &MultiPoly, independent: &SymbolId) -> bool {
    let dependent = [
        SymbolId::new("#y0"),
        SymbolId::new("#y1"),
        SymbolId::new("#y2"),
    ];
    for monomial in poly.terms().keys() {
        let uses_dependent = dependent.iter().any(|name| monomial.contains_key(name));
        if uses_dependent && monomial.contains_key(independent) {
            return false;
        }
        if !uses_dependent && monomial.len() > 1 && monomial.contains_key(independent) {
            // Nonhomogeneous terms may depend on `x`; that is still linear.
            continue;
        }
    }
    true
}

fn ode_order(expr: &Expr, dependent: &SymbolId) -> u8 {
    match expr {
        Expr::Deriv { body, order, .. } if refers_to(body, dependent) => *order,
        Expr::FuncCall { name, order, .. } if name == dependent => *order,
        Expr::Pow(base, exponent) => ode_order(base, dependent).max(ode_order(exponent, dependent)),
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => items
            .iter()
            .map(|item| ode_order(item, dependent))
            .max()
            .unwrap_or(0),
        Expr::Func(_, args) => args
            .iter()
            .map(|item| ode_order(item, dependent))
            .max()
            .unwrap_or(0),
        Expr::Rel(_, left, right) => ode_order(left, dependent).max(ode_order(right, dependent)),
        _ => 0,
    }
}

pub(super) fn refers_to(expr: &Expr, dependent: &SymbolId) -> bool {
    match expr {
        Expr::Symbol(name) => name == dependent,
        Expr::FuncCall { name, .. } => name == dependent,
        other => other.any_child(|child| refers_to(child, dependent)),
    }
}

fn linear_constant_fallback(expr: &Expr, independent: &SymbolId, second_order: bool) -> bool {
    let markers = [
        SymbolId::new("#y0"),
        SymbolId::new("#y1"),
        SymbolId::new("#y2"),
    ];
    if !second_order && contains_symbol(expr, &markers[2]) {
        return false;
    }
    if contains_marker(expr, &markers) {
        return linear_term(expr, &markers, independent, second_order);
    }
    true
}

fn contains_symbol(expr: &Expr, target: &SymbolId) -> bool {
    match expr {
        Expr::Symbol(name) => name == target,
        other => other.any_child(|child| contains_symbol(child, target)),
    }
}

fn contains_marker(expr: &Expr, markers: &[SymbolId; 3]) -> bool {
    match expr {
        Expr::Symbol(name) => markers.contains(name),
        other => other.any_child(|child| contains_marker(child, markers)),
    }
}

fn linear_term(
    expr: &Expr,
    markers: &[SymbolId; 3],
    independent: &SymbolId,
    second_order: bool,
) -> bool {
    match expr {
        Expr::Add(items) => items
            .iter()
            .all(|item| linear_term(item, markers, independent, second_order)),
        Expr::Mul(items) => {
            let dependent = items
                .iter()
                .filter(|item| contains_marker(item, markers))
                .count();
            if dependent == 0 {
                return true;
            }
            dependent == 1
                && items.iter().all(|item| {
                    if contains_marker(item, markers) {
                        linear_term(item, markers, independent, second_order)
                    } else {
                        !second_order || !item.free_symbols().contains(independent)
                    }
                })
        }
        Expr::Pow(base, exponent) => {
            if contains_marker(exponent, markers) {
                return false;
            }
            if !contains_marker(base, markers) {
                return true;
            }
            matches!(exponent.as_ref(), Expr::Int(value) if value.to_i64() == Some(1))
                && linear_term(base, markers, independent, second_order)
        }
        Expr::Func(_, args) => !args.iter().any(|arg| contains_marker(arg, markers)),
        Expr::Symbol(_) => true,
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) => true,
        _ => !contains_marker(expr, markers),
    }
}

// Differentiation alone cannot distinguish a family from one particular solution.
pub(super) fn first_family(
    domain: &Domain,
    equation: &Expr,
    solution: &OdeSolution,
    conditions: &[Expr],
) -> Result<(), VerifyFailure> {
    let relation = &solution.relation;
    let names = equation.free_symbols();
    if !matches!(relation, Expr::Rel(crate::ast::RelOp::Eq, ..))
        || relation.free_symbols().iter().any(|name| {
            name != &solution.independent_var
                && name != &solution.dependent_var
                && !names.contains(name)
                && !solution.constants.contains(name)
        })
        || !real_expression(equation)
        || !real_expression(relation)
    {
        return Err(VerifyFailure::OdeMismatch);
    }
    super::domain_check::check_domain(domain, equation, relation)?;
    super::domain_check_imply::reject_unsatisfiable_const(relation, domain.base_set)?;
    let bad = VerifyFailure::OdeMismatch;
    if !conditions.is_empty() {
        return (solution.constants.is_empty()
            && super::ode_step::reduction::initial_in_domain(domain, solution, conditions)
                == Some(true))
        .then_some(())
        .ok_or(VerifyFailure::OdeIvpMismatch);
    }
    if solution.constants.is_empty()
        && solution.completeness == Completeness::SoundOnly
        && let Expr::Rel(_, left, right) = relation
        && **left == Expr::Symbol(solution.dependent_var.clone())
        && !right.free_symbols().contains(&solution.dependent_var)
    {
        return Ok(());
    }
    let [constant] = solution.constants.as_slice() else {
        return Err(bad);
    };
    if solution.form == OdeForm::Particular
        || !super::ode_step_support::is_constant_symbol(constant)
        || names.contains(constant)
        // An explicit witness need not use the integration constant when
        // it certifies only one solution, without a completeness claim.
        || ((solution.form != OdeForm::Explicit || solution.completeness != Completeness::SoundOnly)
            && !relation.free_symbols().contains(constant))
    {
        return Err(bad);
    }
    let residual = relation_residual(relation);
    if solution.form == OdeForm::Implicit {
        if solution.completeness == Completeness::Complete
            || !affine_constant(&residual, constant, None)
        {
            return Err(bad);
        }
    } else if solution.completeness == Completeness::Complete
        && !affine_constant(&residual, constant, Some(domain))
    {
        return Err(bad);
    }
    Ok(())
}

// Require one additive constant for first integrals, or one nonvanishing homogeneous mode.
fn affine_constant(expr: &Expr, constant: &SymbolId, domain: Option<&Domain>) -> bool {
    match expr {
        Expr::Symbol(name) => name == constant,
        Expr::Add(items) | Expr::Mul(items) => {
            let mut found = false;
            for term in items {
                if term.free_symbols().contains(constant) {
                    if found || !affine_constant(term, constant, domain) {
                        return false;
                    }
                    found = true;
                } else if matches!(expr, Expr::Mul(_)) && !nonzero_multiplier(term, domain) {
                    return false;
                }
            }
            found
        }
        _ => false,
    }
}

pub(super) fn nonzero_multiplier(expr: &Expr, domain: Option<&Domain>) -> bool {
    if let Some(sign) = super::m4_support::sign_of(expr) {
        return !sign.is_eq();
    }
    let Some(domain) = domain else { return false };
    match expr {
        Expr::Pow(base, _) if **base == Expr::constant(MathConst::E) => true,
        Expr::Pow(base, _) => nonzero_multiplier(base, Some(domain)),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            nonzero_multiplier(&args[0], Some(domain))
        }
        _ => super::domain_check_imply::covers_set(
            domain,
            &std::collections::BTreeSet::from([Constraint::NonZero(expr.clone())]),
        )
        .is_ok(),
    }
}

fn real_expression(expr: &Expr) -> bool {
    !matches!(expr, Expr::Const(MathConst::I | MathConst::Infinity))
        && !expr.any_child(|child| !real_expression(child))
}
