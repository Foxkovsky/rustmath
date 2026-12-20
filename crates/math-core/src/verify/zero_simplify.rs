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

/// True when `poly` vanishes under `zeros` (exact divisibility or multivariate linear elimination).
pub(super) fn poly_zero_mod(
    poly: &crate::poly::multivar::MultiPoly,
    zeros: &[crate::poly::multivar::MultiPoly],
) -> bool {
    if poly.is_zero() || zeros.iter().any(|z| sym_surd::divisible(poly, z)) {
        return true;
    }
    reduce_by_linear_zeros(poly, zeros).is_zero()
}

/// Iteratively eliminates variables appearing linearly with constant coefficient in `zeros`.
pub(super) fn reduce_by_linear_zeros(
    poly: &crate::poly::multivar::MultiPoly,
    zeros: &[crate::poly::multivar::MultiPoly],
) -> crate::poly::multivar::MultiPoly {
    let mut active: Vec<crate::poly::multivar::MultiPoly> = zeros.to_vec();
    let mut reduced = poly.clone();
    for _ in 0..8 {
        let Some((sym, rhs)) = active.iter().find_map(extract_linear_elim) else {
            break;
        };
        let Ok(next_red) = reduced.substitute_var(&sym, &rhs) else {
            break;
        };
        let mut next_active = Vec::with_capacity(active.len());
        let mut any_changed = next_red != reduced;
        for z in &active {
            if let Ok(nz) = z.substitute_var(&sym, &rhs) {
                if nz != *z {
                    any_changed = true;
                }
                if !nz.is_zero() {
                    next_active.push(nz);
                }
            }
        }
        reduced = next_red;
        active = next_active;
        if !any_changed {
            break;
        }
    }
    reduced
}

fn extract_linear_elim(
    poly: &crate::poly::multivar::MultiPoly,
) -> Option<(SymbolId, crate::poly::multivar::MultiPoly)> {
    let syms: Vec<SymbolId> = poly.to_expr().free_symbols().into_iter().collect();
    // Pick the lexicographically largest variable that appears linearly with a nonzero constant
    // coefficient (and does not appear in any other term), guaranteeing well-founded termination.
    for sym in syms.into_iter().rev() {
        let coeffs = poly.coeffs_in(&sym);
        if coeffs.keys().next_back().copied() != Some(1) {
            continue;
        }
        let Some(lead) = coeffs.get(&1).and_then(|p| p.as_constant()) else {
            continue;
        };
        if lead.is_zero() {
            continue;
        }
        let rest = coeffs
            .get(&0)
            .cloned()
            .unwrap_or_else(crate::poly::multivar::MultiPoly::zero);
        let Ok(inv) = crate::num::Rat::one().checked_div(&lead.neg_val()) else {
            continue;
        };
        if let Ok(rhs) = rest.checked_scale(&inv) {
            return Some((sym, rhs));
        }
    }
    None
}

/// True when `poly` divides a known nonzero domain guard after substituting linear `Zero` guards,
/// or when a univariate linear `poly` has a root where some `Zero` guard is a nonzero constant.
pub(super) fn nonzero_under_linear_zeros(
    domain: &Domain,
    poly: &crate::poly::multivar::MultiPoly,
) -> bool {
    let zeros = sym_surd::zero_constraints(domain);
    if zeros.is_empty() {
        return false;
    }
    let p_red = reduce_by_linear_zeros(poly, &zeros);
    if p_red.is_zero() {
        return false;
    }
    if p_red.as_constant().is_some() {
        return true;
    }
    if linear_root_contradicts_zero(&p_red, &zeros) {
        return true;
    }
    domain.constraints.iter().any(|c| match c {
        Constraint::NonZero(e) | Constraint::Positive(e) | Constraint::Negative(e) => {
            sym_surd::poly_of(e).is_some_and(|raw| {
                let g = reduce_by_linear_zeros(&raw, &zeros);
                !g.is_zero() && g.exact_div_by(&p_red).ok().flatten().is_some()
            })
        }
        _ => false,
    })
}

/// If `poly = a*v + b` (1-var linear, root `r = -b/a`) and some `z in zeros` satisfies `z(r) != 0`
/// (constant), then `z = 0` implies `poly != 0`.
fn linear_root_contradicts_zero(
    poly: &crate::poly::multivar::MultiPoly,
    zeros: &[crate::poly::multivar::MultiPoly],
) -> bool {
    let Some((sym, root)) = linear_zero_root(poly) else {
        return false;
    };
    let val = crate::poly::multivar::MultiPoly::constant(root);
    zeros.iter().any(|z| {
        z.substitute_var(&sym, &val)
            .ok()
            .and_then(|ev| ev.as_constant().cloned())
            .is_some_and(|c| !c.is_zero())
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
