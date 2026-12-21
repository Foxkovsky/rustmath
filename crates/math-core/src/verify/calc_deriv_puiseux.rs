//! Exact bijective rational-root Puiseux equivalence (`x = t^L`, `2 <= L <= 6`)
//! for verifying algebraic radical antiderivatives and substitutions on `R`.
#![forbid(unsafe_code)]

use crate::ast::{Constraint, Domain, Expr, FuncKind, SymbolId};

/// Proves equivalence of single-variable rational-root expressions (`root(d, x)`, `x^(n/d)`)
/// via exact bijective substitution `x = t^L` (`L = lcm <= 6`; requires `x >= 0` in domain or
/// an even root in both expressions when `L` is even).
pub(crate) fn rational_puiseux_equiv(a: &Expr, b: &Expr, domain: &Domain) -> bool {
    let syms_a = a.free_symbols();
    let syms_b = b.free_symbols();
    if syms_a.len() != 1 || syms_a != syms_b {
        return false;
    }
    let Some(var) = syms_a.into_iter().next() else {
        return false;
    };
    let mut dens = Vec::new();
    collect_root_denoms(a, &var, &mut dens, 0);
    collect_root_denoms(b, &var, &mut dens, 0);
    let mut lcm = 1i64;
    for d in dens {
        let mut x = lcm;
        let mut y = d;
        while y != 0 {
            let r = x % y;
            x = y;
            y = r;
        }
        lcm = lcm.saturating_mul(d / x.max(1));
        if lcm > 6 {
            return false;
        }
    }
    if lcm < 2 {
        return false;
    }
    if lcm % 2 == 0 {
        let x_sym = Expr::Symbol(var.clone());
        let nonneg_ok = domain
            .constraints
            .contains(&Constraint::NonNegative(x_sym.clone()))
            || domain.constraints.contains(&Constraint::Positive(x_sym))
            || (has_even_x_root(a, &var) && has_even_x_root(b, &var));
        if !nonneg_ok {
            return false;
        }
    }
    let t = Expr::Symbol(SymbolId::new("__puiseux_t"));
    let Some(sa) = sub_root_t(a, &var, &t, lcm, 0) else {
        return false;
    };
    let Some(sb) = sub_root_t(b, &var, &t, lcm, 0) else {
        return false;
    };
    super::super::trig_equiv::equivalent(&sa, &sb)
}

fn has_even_x_root(expr: &Expr, var: &SymbolId) -> bool {
    let x = Expr::Symbol(var.clone());
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0] == x => true,
        Expr::Func(FuncKind::Root, a)
            if a.len() == 2
                && (a[1] == x || matches!(&a[1], Expr::Pow(b, _) if b.as_ref() == &x))
                && super::super::exact_eval::constant_rational(&a[0])
                    .filter(|r| r.is_integer())
                    .and_then(|r| r.numer().to_i64())
                    .is_some_and(|d| d >= 2 && d % 2 == 0) =>
        {
            true
        }
        Expr::Pow(b, e)
            if b.as_ref() == &x
                && super::super::exact_eval::constant_rational(e)
                    .and_then(|r| r.denom().to_i64())
                    .is_some_and(|d| d >= 2 && d % 2 == 0) =>
        {
            true
        }
        _ => expr.any_child(|c| has_even_x_root(c, var)),
    }
}

fn collect_root_denoms(expr: &Expr, var: &SymbolId, out: &mut Vec<i64>, depth: usize) {
    if depth > 24 || out.len() >= 12 {
        return;
    }
    let x = Expr::Symbol(var.clone());
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0] == x => out.push(2),
        Expr::Func(FuncKind::Root, a)
            if a.len() == 2
                && (a[1] == x || matches!(&a[1], Expr::Pow(b, _) if b.as_ref() == &x)) =>
        {
            if let Some(d) = super::super::exact_eval::constant_rational(&a[0])
                .filter(|r| r.is_integer())
                .and_then(|r| r.numer().to_i64())
                .filter(|&d| (2..=6).contains(&d))
            {
                out.push(d);
            }
        }
        Expr::Pow(b, e) if b.as_ref() == &x => {
            if let Some(d) = super::super::exact_eval::constant_rational(e)
                .and_then(|r| r.denom().to_i64())
                .filter(|&d| (2..=6).contains(&d))
            {
                out.push(d);
            }
        }
        Expr::Pow(b, e) => {
            collect_root_denoms(b, var, out, depth + 1);
            collect_root_denoms(e, var, out, depth + 1);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for item in xs {
                collect_root_denoms(item, var, out, depth + 1);
            }
        }
        _ => {}
    }
}

fn sub_root_t(expr: &Expr, var: &SymbolId, t: &Expr, lcm: i64, depth: usize) -> Option<Expr> {
    if depth > 48 {
        return None;
    }
    let x = Expr::Symbol(var.clone());
    if expr == &x {
        return Some(Expr::pow(t.clone(), Expr::int(lcm)));
    }
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.as_slice() == [x.clone()] => {
            (lcm % 2 == 0).then(|| Expr::pow(t.clone(), Expr::int(lcm / 2)))
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            if let Some(mapped) = sub_root_node(a, &x, t, lcm) {
                return Some(mapped);
            }
            Some(Expr::func(
                FuncKind::Root,
                vec![a[0].clone(), sub_root_t(&a[1], var, t, lcm, depth + 1)?],
            ))
        }
        Expr::Pow(b, e) if b.as_ref() == &x => {
            if let Some(r) = super::super::exact_eval::constant_rational(e)
                && let (Some(n), Some(d)) = (r.numer().to_i64(), r.denom().to_i64())
                && d >= 1
                && lcm % d == 0
            {
                return Some(Expr::pow(t.clone(), Expr::int(n * (lcm / d))));
            }
            Some(Expr::pow(
                sub_root_t(b, var, t, lcm, depth + 1)?,
                sub_root_t(e, var, t, lcm, depth + 1)?,
            ))
        }
        Expr::Pow(b, e) => Some(Expr::pow(
            sub_root_t(b, var, t, lcm, depth + 1)?,
            sub_root_t(e, var, t, lcm, depth + 1)?,
        )),
        Expr::Add(xs) => xs
            .iter()
            .map(|c| sub_root_t(c, var, t, lcm, depth + 1))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|c| sub_root_t(c, var, t, lcm, depth + 1))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Func(k, xs) => xs
            .iter()
            .map(|c| sub_root_t(c, var, t, lcm, depth + 1))
            .collect::<Option<Vec<_>>>()
            .map(|v| Expr::func(*k, v)),
        other => Some(other.clone()),
    }
}

fn sub_root_node(a: &[Expr], x: &Expr, t: &Expr, lcm: i64) -> Option<Expr> {
    let d = super::super::exact_eval::constant_rational(&a[0])
        .filter(|r| r.is_integer())
        .and_then(|r| r.numer().to_i64())
        .filter(|&d| d >= 2 && lcm % d == 0)?;
    if &a[1] == x {
        return Some(Expr::pow(t.clone(), Expr::int(lcm / d)));
    }
    if let Expr::Pow(b, e) = &a[1]
        && b.as_ref() == x
        && let Some(m) = super::super::exact_eval::constant_rational(e)
            .filter(|r| r.is_integer())
            .and_then(|r| r.numer().to_i64())
    {
        return Some(Expr::pow(t.clone(), Expr::int(m * (lcm / d))));
    }
    None
}
