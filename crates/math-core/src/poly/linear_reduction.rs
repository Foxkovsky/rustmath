//! Eliminate coordinates fixed by polynomial equalities of the form
//! c*x+f(other variables)=0, with c a nonzero rational constant.
use super::MultiPoly;
use crate::ast::SymbolId;
use crate::num::Rat;

#[derive(Default)]
pub(crate) struct LinearReduction {
    substitutions: Vec<(SymbolId, MultiPoly)>,
    pub(crate) remaining: Vec<MultiPoly>,
}

impl LinearReduction {
    pub(crate) fn new(zeros: &[MultiPoly]) -> Self {
        let mut remaining = zeros.to_vec();
        let mut substitutions = Vec::new();
        // Keep a partial reduction on budget exhaustion. Each successful
        // substitution is itself an equality on the original locus.
        for _ in 0..8 {
            let Some((sym, rhs)) = remaining.iter().find_map(extract_linear_elim) else {
                break;
            };
            let Ok(mut next) = remaining
                .iter()
                .map(|z| z.substitute_var(&sym, &rhs))
                .collect::<Result<Vec<_>, _>>()
            else {
                break;
            };
            next.retain(|p| !p.is_zero());
            substitutions.push((sym, rhs));
            remaining = next;
        }
        Self {
            substitutions,
            remaining,
        }
    }

    pub(crate) fn reduce(&self, p: &MultiPoly) -> MultiPoly {
        let mut reduced = p.clone();
        for (v, value) in &self.substitutions {
            let Ok(next) = reduced.substitute_var(v, value) else {
                break;
            };
            reduced = next;
        }
        reduced
    }

    /// Assuming this expression is zero yields a nonzero constant
    /// equation. Failure to eliminate a variable is never a certificate.
    pub(crate) fn excludes_zero(&self, p: &MultiPoly) -> bool {
        if self.remaining.is_empty() || extract_linear_elim(p).is_none() {
            return false;
        }
        let mut extended = vec![p.clone()];
        extended.extend_from_slice(&self.remaining);
        Self::new(&extended)
            .remaining
            .iter()
            .any(|z| z.as_constant().is_some_and(|c| !c.is_zero()))
    }
}

fn extract_linear_elim(poly: &MultiPoly) -> Option<(SymbolId, MultiPoly)> {
    let syms: Vec<SymbolId> = poly.to_expr().free_symbols().into_iter().collect();
    // A nonzero rational leading coefficient introduces no new exclusions.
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
        let rest = coeffs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
        let Ok(inv) = Rat::one().checked_div(&lead.neg_val()) else {
            continue;
        };
        if let Ok(rhs) = rest.checked_scale(&inv) {
            return Some((sym, rhs));
        }
    }
    None
}
