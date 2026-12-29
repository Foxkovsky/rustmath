//! Intrinsic real domains for elementary functions, parameter splits and extrema.
//! Guards follow the input tree before simplification, including nested poles.

use crate::ast::{Constraint, Domain, Expr, FuncKind, MathConst};
use crate::num::Rat;

pub(super) fn intrinsic_domain(expr: &Expr) -> Domain {
    let mut domain = Domain::real();
    collect_intrinsic_domain(expr, &mut domain);
    domain
}

/// Collects intrinsic real-domain constraints required by `expr`.
pub(super) fn collect_intrinsic_domain(expr: &Expr, domain: &mut Domain) {
    match expr {
        Expr::Pow(base, exp) => {
            collect_pow_domain(base, exp, domain);
            collect_intrinsic_domain(base, domain);
            collect_intrinsic_domain(exp, domain);
        }
        Expr::Func(kind, args) => {
            collect_func_domain(*kind, args, domain);
            for a in args {
                collect_intrinsic_domain(a, domain);
            }
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) => {
            for x in xs {
                collect_intrinsic_domain(x, domain);
            }
        }
        Expr::Rel(_, l, r) => {
            collect_intrinsic_domain(l, domain);
            collect_intrinsic_domain(r, domain);
        }
        Expr::Deriv { body, .. } | Expr::Det(body) => collect_intrinsic_domain(body, domain),
        Expr::FuncCall { args, .. } => {
            for a in args {
                collect_intrinsic_domain(a, domain);
            }
        }
        Expr::Sum { lower, upper, .. } => {
            collect_intrinsic_domain(lower, domain);
            collect_intrinsic_domain(upper, domain);
        }
        _ => {}
    }
}

fn collect_pow_domain(base: &Expr, exp: &Expr, domain: &mut Domain) {
    if let Some(r) = as_exact_rat(exp) {
        if (r.is_negative() || r.is_zero()) && !base.free_symbols().is_empty() {
            domain.insert(Constraint::non_zero(base.clone()));
        }
        if r.denom().to_i64().is_some_and(|d| d % 2 == 0) && !base.free_symbols().is_empty() {
            domain.insert(Constraint::non_negative(base.clone()));
        }
    } else if !base.free_symbols().is_empty() {
        if let Expr::Func(FuncKind::Abs, args) = base
            && let [inner] = args.as_slice()
        {
            domain.insert(Constraint::non_zero(inner.clone()));
        } else {
            domain.insert(Constraint::positive(base.clone()));
        }
    }
}

fn collect_func_domain(kind: FuncKind, args: &[Expr], domain: &mut Domain) {
    match (kind, args) {
        (FuncKind::Sqrt, [a]) if !a.free_symbols().is_empty() => {
            domain.insert(Constraint::non_negative(a.clone()));
        }
        (FuncKind::Root, [d, a]) if !a.free_symbols().is_empty() => {
            if as_exact_rat(d)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .is_none_or(|n| n < 2 || n % 2 == 0)
            {
                domain.insert(Constraint::non_negative(a.clone()));
            }
        }
        (FuncKind::Ln | FuncKind::Log10, [a]) if !a.free_symbols().is_empty() => {
            domain.insert(Constraint::positive(a.clone()));
        }
        (FuncKind::Log, [a, b]) => {
            if !a.free_symbols().is_empty() {
                domain.insert(Constraint::positive(a.clone()));
            }
            if !b.free_symbols().is_empty()
                && !matches!(b, Expr::Const(MathConst::E | MathConst::Pi))
            {
                domain.insert(Constraint::positive(b.clone()));
                domain.insert(Constraint::non_zero(Expr::add(vec![
                    b.clone(),
                    Expr::int(-1),
                ])));
            }
        }
        (FuncKind::Tan | FuncKind::Sec, [a]) if !a.free_symbols().is_empty() => {
            domain.insert(Constraint::non_zero(Expr::func(
                FuncKind::Cos,
                vec![a.clone()],
            )));
        }
        (FuncKind::Cot | FuncKind::Csc, [a]) if !a.free_symbols().is_empty() => {
            domain.insert(Constraint::non_zero(Expr::func(
                FuncKind::Sin,
                vec![a.clone()],
            )));
        }
        (FuncKind::Asin | FuncKind::Acos, [a]) if !a.free_symbols().is_empty() => {
            domain.insert(Constraint::NonNegative(Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), Expr::pow(a.clone(), Expr::int(2))]),
            ])));
        }
        _ => {}
    }
}

pub(super) fn as_exact_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(i) => Some(Rat::from_int(i.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Add(xs) => {
            let mut acc = Rat::zero();
            for x in xs {
                acc = acc.checked_add(&as_exact_rat(x)?).ok()?;
            }
            Some(acc)
        }
        Expr::Mul(xs) => {
            let mut acc = Rat::one();
            for x in xs {
                acc = acc.checked_mul(&as_exact_rat(x)?).ok()?;
            }
            Some(acc)
        }
        Expr::Pow(b, e) => {
            let br = as_exact_rat(b)?;
            let er = as_exact_rat(e)?;
            let k = er.is_integer().then(|| er.numer().to_i64())??;
            let k32 = i32::try_from(k).ok()?;
            (k32.unsigned_abs() <= 64).then(|| br.checked_pow(k32).ok())?
        }
        _ => None,
    }
}
