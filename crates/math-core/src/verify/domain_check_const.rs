//! Constant domain-guard rejection for the compositional M3 checkers.

use std::cmp::Ordering;

use crate::ast::{BaseSet, Constraint, Expr, FuncKind, MathConst, VerifyFailure};

use super::{eval, exact_eval, trig_equiv_angles};

/// Rejects a step whose constant subterms violate a hard domain guard.
pub(crate) fn reject_unsatisfiable_const(
    before: &Expr,
    base_set: BaseSet,
) -> Result<(), VerifyFailure> {
    if !matches!(base_set, BaseSet::Real | BaseSet::Integer) {
        return Ok(());
    }
    walk(before)
}

fn walk(expr: &Expr) -> Result<(), VerifyFailure> {
    match expr {
        Expr::Pow(base, exponent) => {
            if let (Some(value), Some(power)) = (
                exact_eval::constant_expr_value(base),
                exact_eval::constant_rational(exponent),
            ) && value.is_zero()
                && power.is_negative()
            {
                return Err(VerifyFailure::MissingDomainGuard(Constraint::NonZero(
                    base.as_ref().clone(),
                )));
            }
            walk(base)?;
            walk(exponent)
        }
        Expr::Func(kind, args) => {
            check_call(*kind, args)?;
            args.iter().try_for_each(walk)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().try_for_each(walk)
        }
        Expr::Rel(_, left, right) => {
            walk(left)?;
            walk(right)
        }
        Expr::Deriv { body, .. } => walk(body),
        Expr::Limit { body, point, .. } => {
            walk(body)?;
            walk(point)
        }
        Expr::Integral { body, bounds, .. } => {
            walk(body)?;
            if let Some((lower, upper)) = bounds {
                walk(lower)?;
                walk(upper)?;
            }
            Ok(())
        }
        Expr::EvalBar {
            body, lower, upper, ..
        } => {
            walk(body)?;
            walk(lower)?;
            walk(upper)
        }
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Const(_)
        | Expr::Symbol(_)
        | Expr::Sum { .. }
        | Expr::Matrix(_)
        | Expr::Det(_)
        | Expr::FuncCall { .. }
        | Expr::Opaque(_) => Ok(()),
    }
}

fn check_call(kind: FuncKind, args: &[Expr]) -> Result<(), VerifyFailure> {
    if kind == FuncKind::Log {
        if let Some(constraint) = check_log(args) {
            return Err(VerifyFailure::MissingDomainGuard(constraint));
        }
        return Ok(());
    }
    if kind == FuncKind::Root {
        if let Some(constraint) = check_root(args) {
            return Err(VerifyFailure::MissingDomainGuard(constraint));
        }
        return Ok(());
    }
    if kind == FuncKind::Mixed {
        if let [_, _, den] = args
            && exact_eval::constant_expr_value(den).is_some_and(|value| value.is_zero())
        {
            return Err(VerifyFailure::MissingDomainGuard(Constraint::NonZero(
                den.clone(),
            )));
        }
        return Ok(());
    }
    let Some(argument) = args.first() else {
        return Ok(());
    };
    if !argument.free_symbols().is_empty() {
        return Ok(());
    }
    if trig_equiv_angles::is_closed_pole(kind, argument) {
        return Err(VerifyFailure::MissingDomainGuard(Constraint::NonZero(
            Expr::int(0),
        )));
    }
    let Some(value) = exact_eval::constant_expr_value(argument) else {
        return Ok(());
    };
    let sign = value.sign_real().ok();
    let guard = match kind {
        FuncKind::Ln | FuncKind::Log10 => {
            (sign != Some(Ordering::Greater)).then(|| Constraint::Positive(argument.clone()))
        }
        FuncKind::Sqrt => {
            (sign == Some(Ordering::Less)).then(|| Constraint::NonNegative(argument.clone()))
        }
        _ => None,
    };
    match guard {
        Some(constraint) => Err(VerifyFailure::MissingDomainGuard(constraint)),
        None => Ok(()),
    }
}

fn check_log(args: &[Expr]) -> Option<Constraint> {
    let argument = args.first()?;
    if argument.free_symbols().is_empty()
        && let Some(value) = exact_eval::constant_expr_value(argument)
        && value.sign_real().ok() != Some(Ordering::Greater)
    {
        return Some(Constraint::Positive(argument.clone()));
    }
    let base = args.get(1)?;
    if !base.free_symbols().is_empty() {
        return None;
    }
    let base_value = exact_eval::constant_expr_value(base)?;
    let sign = base_value.sign_real().ok();
    if sign != Some(Ordering::Greater) || base_value == eval::one_surd() {
        return Some(Constraint::NonZero(Expr::add(vec![
            base.clone(),
            Expr::int(-1),
        ])));
    }
    None
}

fn check_root(args: &[Expr]) -> Option<Constraint> {
    let degree = args.first()?;
    let radicand = args.get(1)?;
    if !radicand.free_symbols().is_empty() {
        return None;
    }
    let even = exact_eval::constant_rational(degree)
        .and_then(|value| value.is_integer().then(|| value.numer().to_i64()).flatten())
        .is_none_or(|value| value < 2 || value % 2 == 0);
    let radicand_value = exact_eval::constant_expr_value(radicand)?;
    (even && radicand_value.sign_real().ok() == Some(Ordering::Less))
        .then(|| Constraint::NonNegative(radicand.clone()))
}

pub(super) fn constant_positive(expr: &Expr) -> bool {
    if matches!(expr, Expr::Const(MathConst::E | MathConst::Pi)) {
        return true;
    }
    if exact_eval::is_provably_positive_const(expr) {
        return true;
    }
    if exact_eval::constant_expr_value(expr)
        .is_some_and(|value| value.sign_real().ok() == Some(Ordering::Greater))
    {
        return true;
    }
    match expr {
        Expr::Pow(base, exponent) => {
            constant_positive(base) && exact_eval::constant_rational(exponent).is_some()
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            exact_eval::constant_rational(&args[0])
                .is_some_and(|d| d.is_integer() && d.numer().to_i64().is_some_and(|n| n >= 2))
                && constant_positive(&args[1])
        }
        _ => false,
    }
}

pub(super) fn constant_nonnegative(expr: &Expr) -> bool {
    constant_positive(expr)
        || exact_eval::constant_expr_value(expr).is_some_and(|value| {
            matches!(
                value.sign_real().ok(),
                Some(Ordering::Greater | Ordering::Equal)
            )
        })
}

/// Certify signs of products even when direct interval bounds straddle zero.
/// For example ln(2/5)-ln(3/5) is negative by monotonicity at 2/3.
pub(super) fn certified_sign(expr: &Expr) -> Option<Ordering> {
    if !expr.free_symbols().is_empty() {
        return None;
    }
    if let Some(value) = atom_sign(expr) {
        return Some(value);
    }
    if !matches!(expr, Expr::Mul(_) | Expr::Pow(..)) {
        return None;
    }
    let mut sign = Ordering::Greater;
    crate::poly::sign_product::visit_atoms(
        expr,
        |e| exact_eval::as_int(e)?.to_i64(),
        |factor, m| {
            match atom_sign(factor)? {
                Ordering::Equal if m < 0 => return None,
                Ordering::Equal => sign = Ordering::Equal,
                Ordering::Less if m % 2 != 0 => sign = sign.reverse(),
                _ => {}
            }
            Some(())
        },
    )?;
    Some(sign)
}
fn atom_sign(e: &Expr) -> Option<Ordering> {
    if let Some(v) = exact_eval::constant_expr_value(e) {
        return v.sign_real().ok();
    }
    if let Some(s) = super::exact_log_sum_sign(e) {
        return Some(s);
    }
    let (lo, hi) = super::rat_interval::rat_interval(e, 0)?;
    if lo.is_positive() {
        Some(Ordering::Greater)
    } else if hi.is_negative() {
        Some(Ordering::Less)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signs_of_log_quotients_and_undefined_reciprocals() {
        let ln = |n| Expr::func(FuncKind::Ln, vec![Expr::rat(n, 5)]);
        let diff = |a, b| Expr::add(vec![ln(a), Expr::mul(vec![Expr::int(-1), ln(b)])]);
        let ratio = |n, d| Expr::mul(vec![n, Expr::pow(d, Expr::int(-1))]);
        assert_eq!(
            certified_sign(&ratio(ln(4), diff(2, 3))),
            Some(Ordering::Greater)
        );
        assert_eq!(
            certified_sign(&ratio(ln(4), diff(3, 2))),
            Some(Ordering::Less)
        );
        assert_eq!(certified_sign(&ratio(ln(4), diff(3, 3))), None);
        let inv = |v| Expr::pow(v, Expr::int(-1));
        for n in [4, 5, 6] {
            let pair = Expr::add(vec![
                inv(Expr::func(FuncKind::Ln, vec![Expr::int(n)])),
                inv(ln(1)),
            ]);
            match n.cmp(&5) {
                Ordering::Less => assert_eq!(certified_sign(&pair), Some(Ordering::Greater)),
                Ordering::Greater => assert_eq!(certified_sign(&pair), Some(Ordering::Less)),
                Ordering::Equal => assert!(!matches!(
                    certified_sign(&pair),
                    Some(Ordering::Greater | Ordering::Less)
                )),
            }
        }
        assert_eq!(certified_sign(&ratio(diff(4, 4), diff(3, 3))), None);
    }
}
