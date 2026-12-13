//! Guarded identity domains for logarithmic equations.

use crate::ast::{Constraint, Domain, Expr, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::alg_eq;

/// Builds the guarded domain for an identity claim, or `None` when no witness exists.
pub(super) fn identity_domain(guards: &[Constraint], var: &SymbolId) -> Option<Domain> {
    if guards.is_empty() || !domain_has_witness(guards, var) {
        return None;
    }
    let mut domain = Domain::real();
    for guard in guards {
        domain.insert(guard.clone());
    }
    Some(domain)
}

/// Proves the guard set nonempty by finding one exact rational witness.
fn domain_has_witness(guards: &[Constraint], var: &SymbolId) -> bool {
    const CANDIDATES: [(i64, i64); 12] = [
        (1, 1),
        (2, 1),
        (1, 2),
        (3, 1),
        (6, 1),
        (10, 1),
        (100, 1),
        (3, 2),
        (-1, 1),
        (-2, 1),
        (-1, 2),
        (0, 1),
    ];
    CANDIDATES.iter().any(|(numer, denom)| {
        let Ok(value) = Rat::new(Int::from_i64(*numer), Int::from_i64(*denom)) else {
            return false;
        };
        let point = Expr::Rat(value);
        guards
            .iter()
            .all(|guard| guard_holds_at(guard, var, &point))
    })
}

fn guard_holds_at(guard: &Constraint, var: &SymbolId, point: &Expr) -> bool {
    let Constraint::Positive(argument) = guard else {
        return false;
    };
    let Ok(Some(value)) = alg_eq::value_at(argument, var, point) else {
        return false;
    };
    QuadSurd::try_from_expr(&value)
        .ok()
        .flatten()
        .and_then(|surd| surd.sign_real().ok())
        == Some(core::cmp::Ordering::Greater)
}
