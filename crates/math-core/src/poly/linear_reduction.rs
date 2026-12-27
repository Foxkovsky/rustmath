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

    /// If p=0, every existing nonzero guard must stay nonzero and
    /// every remaining equation must vanish. Exact division by the
    /// specialized guards can certify a contradiction without guessing roots.
    pub(crate) fn excludes_zero(&self, p: &MultiPoly, nonzero: &[MultiPoly]) -> bool {
        if self.remaining.is_empty() || extract_linear_elim(p).is_none() {
            return false;
        }
        let mut extended = vec![p.clone()];
        extended.extend_from_slice(&self.remaining);
        let reduced = Self::new(&extended);
        let known = nonzero
            .iter()
            .map(|g| reduced.reduce(g))
            .collect::<Vec<_>>();
        known.iter().any(MultiPoly::is_zero)
            || reduced.remaining.iter().any(|z| {
                !z.is_zero()
                    && super::mgcd::unproven_factor(z, &known)
                        .as_constant()
                        .is_some()
            })
    }
}

impl MultiPoly {
    /// Zero has an empty term map. A nonconstant coefficient is never zero by default.
    pub(crate) fn constant_value(&self) -> Option<Rat> {
        if self.is_zero() {
            Some(Rat::zero())
        } else {
            self.as_constant().cloned()
        }
    }

    /// Recover a base of c*(x-r)^k, k>1, with r a polynomial in the
    /// other coordinates. The next coefficient suggests r, but the
    /// expansion must agree in *every* term before erasing multiplicity.
    /// This preserves equality and disequality only.
    pub(crate) fn repeated_base(&self) -> Option<Self> {
        self.terms()
            .keys()
            .filter_map(|m| {
                let (x, &k) = m.first_key_value()?;
                (m.len() == 1 && k > 1 && self.degree_in(x) == k).then_some((x, k))
            })
            .find_map(|(x, k)| {
                let coeffs = self.coeffs_in(x);
                let lead = coeffs.get(&k)?.as_constant()?;
                let mut base = Self::var(x.clone());
                if let Some(next) = coeffs.get(&(k - 1)) {
                    let scale = lead.checked_mul(&Rat::from_i64(i64::from(k))).ok()?;
                    let inv = Rat::one().checked_div(&scale).ok()?;
                    base = base.checked_add(&next.checked_scale(&inv).ok()?).ok()?;
                } else if coeffs.len() > 1 {
                    return None;
                }
                let check = base.checked_pow(k).ok()?.checked_scale(lead).ok()?;
                (check == *self).then_some(base)
            })
    }

    /// The unique rational point of c*(x-r)^k for constant r and c != 0.
    pub(crate) fn single_zero(&self) -> Option<(SymbolId, Rat)> {
        self.linear_root()
            .or_else(|| self.repeated_base()?.linear_root())
    }
}

fn extract_linear_elim(poly: &MultiPoly) -> Option<(SymbolId, MultiPoly)> {
    let base = poly.repeated_base();
    let poly = base.as_ref().unwrap_or(poly);
    if let Some((x, r)) = poly.linear_root() {
        return Some((x, MultiPoly::constant(r)));
    }
    let syms: std::collections::BTreeSet<_> = poly
        .terms()
        .keys()
        .flat_map(|m| m.keys().cloned())
        .collect();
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Unsupported;

    #[test]
    fn only_a_proved_power_can_be_replaced_by_its_base() -> Result<(), Unsupported> {
        let v = |name| MultiPoly::var(SymbolId::new(name));
        let base = v("a")
            .checked_pow(2)?
            .checked_sub(&v("b"))?
            .checked_add(&MultiPoly::one())?;
        for k in 1..=4 {
            let p = base.checked_pow(k)?.checked_scale(&Rat::from_i64(-3))?;
            let reduction = LinearReduction::new(std::slice::from_ref(&p));
            assert!(reduction.reduce(&base).is_zero());
            let different = p.checked_add(&MultiPoly::one())?;
            assert!(!LinearReduction::new(&[different]).reduce(&base).is_zero());
        }
        let product = base.checked_mul(&v("c"))?;
        assert!(!LinearReduction::new(&[product]).reduce(&base).is_zero());
        Ok(())
    }
}
