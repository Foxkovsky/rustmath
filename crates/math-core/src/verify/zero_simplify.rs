//! Exact zero substitution and collapse used by symbolic answer certificates.

use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Domain, Expr, FuncKind, MathConst, SymbolId};

use super::{domain_check, exact_eval, sym_surd};

const MAX_DEPTH: usize = 64;

/// Symbols pinned to zero by single-variable zero constraints.
pub(super) fn zero_atoms(domain: &Domain) -> BTreeSet<SymbolId> {
    let mut atoms = BTreeSet::new();
    for poly in sym_surd::zero_constraints(domain) {
        let mut terms = poly.terms().iter();
        let Some((monomial, coefficient)) = terms.next() else {
            continue;
        };
        if terms.next().is_some() || coefficient.is_zero() || monomial.len() != 1 {
            continue;
        }
        // A lone monomial `c * u^k = 0` forces `u = 0` over the reals.
        if let Some((symbol, _)) = monomial.iter().next() {
            atoms.insert(symbol.clone());
        }
    }
    atoms
}

/// Substitutes zero atoms and folds exact zero factors under `domain`.
pub(super) fn normalize(expr: &Expr, domain: &Domain) -> Expr {
    let zeros = zero_atoms(domain);
    collapse(&substitute_zero_symbols(expr, &zeros, 0), domain, 0)
}

fn substitute_zero_symbols(expr: &Expr, zeros: &BTreeSet<SymbolId>, depth: usize) -> Expr {
    if depth > MAX_DEPTH {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(name) if zeros.contains(name) => Expr::int(0),
        Expr::Const(MathConst::Pi) if zeros.contains(&super::eval::const_atom("pi")) => {
            Expr::int(0)
        }
        Expr::Const(MathConst::E) if zeros.contains(&super::eval::const_atom("exp")) => {
            Expr::int(0)
        }
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| substitute_zero_symbols(item, zeros, next))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| substitute_zero_symbols(item, zeros, next))
                .collect(),
        ),
        Expr::Pow(base, exponent) => Expr::pow(
            substitute_zero_symbols(base, zeros, next),
            substitute_zero_symbols(exponent, zeros, next),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| substitute_zero_symbols(arg, zeros, next))
                .collect(),
        ),
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            substitute_zero_symbols(left, zeros, next),
            substitute_zero_symbols(right, zeros, next),
        ),
        Expr::System(items) => Expr::system(
            items
                .iter()
                .map(|item| substitute_zero_symbols(item, zeros, next))
                .collect(),
        ),
        _ => expr.clone(),
    }
}

/// Folds `0 * total -> 0`, `0 / nonzero -> 0`, `sqrt(0) -> 0`, `abs(0) -> 0`.
pub(super) fn collapse(expr: &Expr, domain: &Domain, depth: usize) -> Expr {
    if depth > MAX_DEPTH {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Add(items) => {
            let items = items
                .iter()
                .map(|item| collapse(item, domain, next))
                .filter(|item| !is_zero_value(item))
                .collect::<Vec<_>>();
            if items.is_empty() {
                return Expr::int(0);
            }
            if let [single] = items.as_slice() {
                return single.clone();
            }
            Expr::add(items)
        }
        Expr::Mul(items) => {
            let items = items
                .iter()
                .map(|item| collapse(item, domain, next))
                .collect::<Vec<_>>();
            if items.len() > 1
                && items.iter().any(is_zero_value)
                && items.iter().all(|item| is_safe_factor(item, domain, next))
            {
                return Expr::int(0);
            }
            if let [single] = items.as_slice() {
                return single.clone();
            }
            Expr::mul(items)
        }
        Expr::Pow(base, exponent) => {
            let base = collapse(base, domain, next);
            let exponent = collapse(exponent, domain, next);
            if is_zero_value(&base) && matches!(&exponent, Expr::Int(value) if value.is_positive())
            {
                return Expr::int(0);
            }
            Expr::pow(base, exponent)
        }
        Expr::Func(kind @ (FuncKind::Sqrt | FuncKind::Abs), args) if args.len() == 1 => {
            let argument = collapse(&args[0], domain, next);
            if is_zero_value(&argument) {
                Expr::int(0)
            } else {
                Expr::func(*kind, vec![argument])
            }
        }
        _ => expr.clone(),
    }
}

pub(super) fn is_zero_value(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.is_zero(),
        Expr::Rat(value) => value.is_zero(),
        _ => false,
    }
}

fn is_safe_factor(expr: &Expr, domain: &Domain, depth: usize) -> bool {
    is_total_factor(expr, depth) || is_guarded_reciprocal(expr, domain, depth)
}

fn is_guarded_reciprocal(expr: &Expr, domain: &Domain, depth: usize) -> bool {
    let Expr::Pow(base, exponent) = expr else {
        return false;
    };
    matches!(exponent.as_ref(), Expr::Int(value) if value.is_negative())
        && is_total_factor(base, depth + 1)
        && domain_check::covers(domain, &Constraint::NonZero(base.as_ref().clone()))
}

/// Conservative totality check: division-free arithmetic over symbols.
fn is_total_factor(expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(items) | Expr::Mul(items) => items.iter().all(|item| is_total_factor(item, next)),
        Expr::Pow(base, exponent) => {
            matches!(exponent.as_ref(), Expr::Int(value) if value.is_positive())
                && is_total_factor(base, next)
        }
        Expr::Func(FuncKind::Abs, args) => args.len() == 1 && is_total_factor(&args[0], next),
        Expr::Func(FuncKind::Sqrt, args) => args.len() == 1 && non_negative_constant(&args[0]),
        _ => false,
    }
}

fn non_negative_constant(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => !value.is_negative(),
        Expr::Rat(value) => !value.is_negative(),
        _ => false,
    }
}

pub(super) fn provably_nonzero(domain: &Domain, expr: &Expr) -> bool {
    let nonzero = |candidate: &Expr| {
        super::domain_check_imply::covers_set(
            domain,
            &BTreeSet::from([Constraint::NonZero(candidate.clone())]),
        )
        .is_ok()
    };
    if nonzero(expr) {
        return true;
    }
    // Over the reals `u^k != 0` for positive `k` implies `u != 0`.
    (2..=4).any(|power| nonzero(&Expr::pow(expr.clone(), Expr::int(power))))
}

pub(super) fn provably_negative(domain: &Domain, expr: &Expr) -> bool {
    if !matches!(domain.base_set, BaseSet::Real | BaseSet::Integer) {
        return false;
    }
    domain_check::covers(domain, &Constraint::Negative(expr.clone()))
        || exact_eval::constant_rational(expr).is_some_and(|value| value.is_negative())
}

pub(super) fn provably_nonnegative(domain: &Domain, expr: &Expr) -> bool {
    provably_nonnegative_at(domain, expr, 0)
}

fn provably_nonnegative_at(domain: &Domain, expr: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH || !matches!(domain.base_set, BaseSet::Real | BaseSet::Integer) {
        return false;
    }
    if domain_check::covers(domain, &Constraint::NonNegative(expr.clone())) {
        return true;
    }
    if exact_eval::constant_rational(expr).is_some_and(|value| !value.is_negative()) {
        return true;
    }
    match expr {
        Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Func(FuncKind::Abs, args) => {
            args.len() == 1
                && !contains_imaginary(&args[0])
                && domain_check::check_domain(domain, &args[0], &Expr::int(0)).is_ok()
        }
        Expr::Pow(base, exponent)
            if !contains_imaginary(base)
                && domain_check::check_domain(domain, base, &Expr::int(0)).is_ok() =>
        {
            exact_eval::constant_rational(exponent).is_some_and(|value| {
                let two = crate::num::Int::from_i64(2);
                let even_num = value
                    .numer()
                    .checked_rem_euclid(&two)
                    .is_ok_and(|rem| rem.is_zero());
                let even_den = value
                    .denom()
                    .checked_rem_euclid(&two)
                    .is_ok_and(|rem| rem.is_zero());
                value.is_positive()
                    && (even_num
                        || (even_den
                            && domain_check::covers(
                                domain,
                                &Constraint::NonNegative((**base).clone()),
                            )))
            })
        }
        Expr::Mul(items) | Expr::Add(items) => {
            !items.is_empty()
                && items
                    .iter()
                    .all(|item| provably_nonnegative_at(domain, item, depth + 1))
        }
        _ => false,
    }
}

fn contains_imaginary(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::I)) || expr.any_child(contains_imaginary)
}

/// Evaluates `poly` under any univariate linear `Zero(c*s + d)` constraints in `domain`.
pub(super) fn sign_under_linear_zeros(
    domain: &Domain,
    poly: &crate::poly::multivar::MultiPoly,
) -> Option<super::sym_surd::Sign> {
    use crate::poly::multivar::MultiPoly;
    let mut reduced = poly.clone();
    let mut changed = false;
    for constraint in &domain.constraints {
        let Constraint::Zero(expr) = constraint else {
            continue;
        };
        let Some(z) = super::sym_surd::poly_of(expr) else {
            continue;
        };
        let Some((sym, root)) = linear_zero_root(&z) else {
            continue;
        };
        if let Ok(next) = reduced.substitute_var(&sym, &MultiPoly::constant(root))
            && next != reduced
        {
            reduced = next;
            changed = true;
        }
    }
    if !changed {
        return None;
    }
    if reduced.is_zero() {
        return Some(super::sym_surd::Sign::Zero);
    }
    reduced.as_constant().map(|v| {
        if v.is_positive() {
            super::sym_surd::Sign::Positive
        } else {
            super::sym_surd::Sign::Negative
        }
    })
}

/// True when `poly` divides a known nonzero domain guard after substituting linear `Zero` guards.
pub(super) fn nonzero_under_linear_zeros(
    domain: &Domain,
    poly: &crate::poly::multivar::MultiPoly,
) -> bool {
    use crate::poly::multivar::MultiPoly;
    let subs: Vec<_> = domain
        .constraints
        .iter()
        .filter_map(|c| match c {
            Constraint::Zero(e) => linear_zero_root(&super::sym_surd::poly_of(e)?),
            _ => None,
        })
        .collect();
    if subs.is_empty() {
        return false;
    }
    let apply = |mut p: MultiPoly| -> Option<MultiPoly> {
        for (sym, val) in &subs {
            p = p
                .substitute_var(sym, &MultiPoly::constant(val.clone()))
                .ok()?;
        }
        Some(p)
    };
    let Some(p_red) = apply(poly.clone()).filter(|p| !p.is_zero()) else {
        return false;
    };
    if p_red.as_constant().is_some() {
        return true;
    }
    domain.constraints.iter().any(|c| match c {
        Constraint::NonZero(e) | Constraint::Positive(e) | Constraint::Negative(e) => {
            super::sym_surd::poly_of(e)
                .and_then(&apply)
                .is_some_and(|g| !g.is_zero() && g.exact_div_by(&p_red).ok().flatten().is_some())
        }
        _ => false,
    })
}

fn linear_zero_root(
    poly: &crate::poly::multivar::MultiPoly,
) -> Option<(crate::ast::SymbolId, crate::num::Rat)> {
    let mut sym: Option<crate::ast::SymbolId> = None;
    let (mut lin, mut c) = (crate::num::Rat::zero(), crate::num::Rat::zero());
    for (m, coeff) in poly.terms() {
        match m.len() {
            0 => c = coeff.clone(),
            1 => {
                let (name, &exp) = m.iter().next()?;
                if exp != 1 || sym.as_ref().is_some_and(|prev| prev != name) {
                    return None;
                }
                sym = Some(name.clone());
                lin = coeff.clone();
            }
            _ => return None,
        }
    }
    (!lin.is_zero()).then(|| Some((sym?, c.neg_val().checked_div(&lin).ok()?)))?
}
