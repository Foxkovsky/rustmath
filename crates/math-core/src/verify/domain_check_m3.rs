//! M3 trigonometric, hyperbolic and calculus domain guards.
//!
//! Every guard here is derived directly from the expression; rule metadata and
//! canonicalizer behavior are never trusted.

use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Expr, FuncKind};

use super::calc_improper_asym::trig_const_avoids_pole;

/// Derives the M3 function guards, returning `true` when `kind` was handled.
pub(super) fn function_required(
    kind: &FuncKind,
    args: &[Expr],
    base_set: BaseSet,
    out: &mut BTreeSet<Constraint>,
) -> bool {
    if !matches!(base_set, BaseSet::Real | BaseSet::Integer) {
        return false;
    }
    let Some(argument) = args.first() else {
        return false;
    };
    if closed_trig_defined(*kind, argument) {
        return true;
    }
    match kind {
        FuncKind::Tan | FuncKind::Sec => {
            out.insert(Constraint::NonZero(cos(argument)));
        }
        FuncKind::Cot | FuncKind::Csc => {
            out.insert(Constraint::NonZero(sin(argument)));
        }
        FuncKind::Coth | FuncKind::Csch => {
            let denom = if argument.free_symbols().is_empty() {
                argument.clone()
            } else {
                sinh(argument)
            };
            out.insert(Constraint::NonZero(denom));
        }
        FuncKind::Asin | FuncKind::Acos => {
            out.insert(Constraint::NonNegative(one_minus_square(argument)));
        }
        FuncKind::Asec | FuncKind::Acsc => {
            out.insert(Constraint::NonNegative(square_minus_one(argument)));
        }
        FuncKind::Acosh => {
            out.insert(Constraint::NonNegative(Expr::add(vec![
                Expr::int(-1),
                argument.clone(),
            ])));
        }
        FuncKind::Atanh => {
            out.insert(Constraint::Positive(one_minus_square(argument)));
        }
        FuncKind::Acoth => {
            out.insert(Constraint::Positive(square_minus_one(argument)));
        }
        FuncKind::Asech => {
            out.insert(Constraint::Positive(argument.clone()));
            out.insert(Constraint::NonNegative(Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), argument.clone()]),
            ])));
        }
        FuncKind::Acsch | FuncKind::Ci | FuncKind::Ei => {
            out.insert(Constraint::NonZero(argument.clone()));
        }
        FuncKind::Li => {
            out.insert(Constraint::Positive(argument.clone()));
            out.insert(Constraint::NonZero(Expr::ln(argument.clone())));
        }
        _ => return false,
    }
    true
}

fn closed_trig_defined(kind: FuncKind, argument: &Expr) -> bool {
    use FuncKind::{Acos, Asin, Cos, Cot, Csc, Sec, Sin, Tan};

    if !argument.free_symbols().is_empty() {
        return false;
    }
    if let Expr::Func(inner, args) = argument
        && let [u] = args.as_slice()
    {
        match (kind, inner) {
            (Asin | Acos, Sin | Cos) => return super::rat_interval::is_finite_real_const(u, 0),
            // The inner inverse function's own domain is collected independently.
            (Tan | Sec, Acos) | (Cot | Csc, Asin) => {
                return super::exact_eval::constant_rational(u).is_some_and(|r| !r.is_zero());
            }
            _ => {}
        }
    }
    matches!(kind, Tan | Sec | Cot | Csc) && trig_const_avoids_pole(kind, argument)
}

fn collect_bound_integral(
    integrand: &Expr,
    dummy: &crate::ast::SymbolId,
    lower: &Expr,
    upper: &Expr,
    base_set: BaseSet,
    out: &mut BTreeSet<Constraint>,
) {
    let mut inner = BTreeSet::new();
    super::domain_check::collect_required(integrand, base_set, &mut inner);
    for c in inner {
        let c_expr = match &c {
            Constraint::NonZero(e)
            | Constraint::NonNegative(e)
            | Constraint::Positive(e)
            | Constraint::Negative(e)
            | Constraint::Zero(e) => e,
        };
        if !c_expr.free_symbols().contains(dummy) {
            out.insert(c);
        }
    }
    super::domain_check::collect_required(lower, base_set, out);
    super::domain_check::collect_required(upper, base_set, out);
}

/// Recurses into a calculus node to collect guards from its subexpressions.
pub(super) fn collect_calculus(expr: &Expr, base_set: BaseSet, out: &mut BTreeSet<Constraint>) {
    match expr {
        Expr::Deriv { body, .. } => {
            if let Expr::Integral {
                body: integrand,
                var: Some(dummy),
                bounds: Some((lower, upper)),
            } = body.as_ref()
            {
                collect_bound_integral(integrand, dummy, lower, upper, base_set, out);
            } else {
                super::domain_check::collect_required(body, base_set, out);
            }
        }
        Expr::Limit { body, point, .. } => {
            super::domain_check::collect_required(body, base_set, out);
            super::domain_check::collect_required(point, base_set, out);
        }
        Expr::Integral { body, var, bounds } => {
            if let (Some(dummy), Some((lower, upper))) = (var, bounds) {
                collect_bound_integral(body, dummy, lower, upper, base_set, out);
            } else {
                super::domain_check::collect_required(body, base_set, out);
                if let Some((lower, upper)) = bounds {
                    super::domain_check::collect_required(lower, base_set, out);
                    super::domain_check::collect_required(upper, base_set, out);
                }
            }
        }
        Expr::EvalBar {
            body, lower, upper, ..
        } => {
            super::domain_check::collect_required(body, base_set, out);
            super::domain_check::collect_required(lower, base_set, out);
            super::domain_check::collect_required(upper, base_set, out);
        }
        _ => {}
    }
}

fn one_minus_square(argument: &Expr) -> Expr {
    Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![
            Expr::int(-1),
            Expr::pow(argument.clone(), Expr::int(2)),
        ]),
    ])
}

fn square_minus_one(argument: &Expr) -> Expr {
    Expr::add(vec![
        Expr::int(-1),
        Expr::pow(argument.clone(), Expr::int(2)),
    ])
}

fn sin(argument: &Expr) -> Expr {
    Expr::func(FuncKind::Sin, vec![argument.clone()])
}

fn cos(argument: &Expr) -> Expr {
    Expr::func(FuncKind::Cos, vec![argument.clone()])
}

fn sinh(argument: &Expr) -> Expr {
    Expr::func(FuncKind::Sinh, vec![argument.clone()])
}

/// Collects M4 guards by traversing summands, matrix cells, determinants and calls.
pub(super) fn collect_m4(expr: &Expr, base_set: BaseSet, out: &mut BTreeSet<Constraint>) {
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => {
            let mut inner = BTreeSet::new();
            super::domain_check::collect_required_with_int_var(
                body,
                base_set,
                Some(var),
                &mut inner,
            );
            for constraint in inner {
                if !constraint_expr(&constraint).free_symbols().contains(var) {
                    out.insert(constraint);
                }
            }
            super::domain_check::collect_required(lower, base_set, out);
            super::domain_check::collect_required(upper, base_set, out);
        }
        Expr::Matrix(rows) => {
            for cell in rows.iter().flatten() {
                super::domain_check::collect_required(cell, base_set, out);
            }
        }
        Expr::Det(inner) => super::domain_check::collect_required(inner, base_set, out),
        Expr::FuncCall { args, .. } => {
            for arg in args {
                super::domain_check::collect_required(arg, base_set, out);
            }
        }
        _ => {}
    }
}

fn constraint_expr(constraint: &Constraint) -> &Expr {
    match constraint {
        Constraint::NonZero(e)
        | Constraint::NonNegative(e)
        | Constraint::Positive(e)
        | Constraint::Negative(e)
        | Constraint::Zero(e) => e,
    }
}

/// Checks whether polynomial scaling of `active` implies `needed`.
pub(super) fn sym_covers(active: &crate::ast::Domain, needed: &Constraint) -> bool {
    use super::sym_surd::{Sign, sign_of};
    let expr = constraint_expr(needed);
    let Some(poly) = crate::poly::multivar::MultiPoly::from_expr(expr)
        .ok()
        .flatten()
    else {
        return false;
    };
    let Some(sign) = sign_of(active, &poly) else {
        return false;
    };
    match needed {
        Constraint::NonZero(_) => matches!(sign, Sign::Positive | Sign::Negative | Sign::NonZero),
        Constraint::NonNegative(_) => {
            matches!(sign, Sign::Positive | Sign::NonNegative | Sign::Zero)
        }
        Constraint::Positive(_) => sign == Sign::Positive,
        Constraint::Negative(_) => sign == Sign::Negative,
        Constraint::Zero(_) => sign == Sign::Zero,
    }
}
