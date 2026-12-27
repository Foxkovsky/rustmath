//! Polynomial consequences of parameter and input-domain restrictions.
use super::{Condition, Constraint, Decision, Domain, P, SymbolId, substitute_parameters};
use crate::poly::linear_reduction::LinearReduction;

#[derive(Default)]
pub(super) struct Facts {
    zero: Vec<P>,
    reduction: LinearReduction,
    zero_vars: std::collections::BTreeSet<SymbolId>,
    nonzero: Vec<P>,
}

impl Facts {
    pub(super) fn new(domain: &Domain, condition: &Condition) -> Option<Self> {
        let mut result = Self::default();
        for c in &domain.constraints {
            let terms = match c {
                Constraint::NonZero(e) => (&mut result.nonzero, e),
                Constraint::Zero(e) => (&mut result.zero, e),
                _ => continue,
            };
            let expr = substitute_parameters(terms.1, condition);
            if let Some(p) = P::from_expr(&expr).ok()?
                && !p.is_zero()
                && p.as_constant().is_none()
            {
                terms.0.push(p);
            }
        }
        result.reduction = LinearReduction::new(&result.zero);
        let reduced_guards = result
            .nonzero
            .iter()
            .map(|g| result.reduction.reduce(g))
            .filter(|g| g.as_constant().is_none() && !g.is_zero())
            .collect::<Vec<_>>();
        result.nonzero.extend(reduced_guards);
        for p in &result.zero {
            // A nonzero equality after setting t=0 proves that t itself
            // cannot vanish here, even if the remaining coefficient depends
            // on a parameter (e.g. 2m-mn+n^2=0 with m nonzero).
            for v in p.to_expr().free_symbols() {
                let atom = P::var(v.clone());
                if !result.known_factor(&atom)
                    && p.substitute_var(&v, &P::zero())
                        .is_ok_and(|at_zero| result.nonzero(&at_zero))
                {
                    result.nonzero.push(atom);
                }
            }
        }
        for p in &result.zero {
            if p.terms().len() == 1 || p.even_form_sign().is_some() {
                for m in p.terms().keys().filter(|m| m.len() == 1) {
                    result.zero_vars.extend(m.keys().cloned());
                }
            }
        }
        Some(result)
    }

    pub(super) fn vanishes(&self, p: &P) -> bool {
        p.terms()
            .keys()
            .all(|m| m.keys().any(|v| self.zero_vars.contains(v)))
            || self
                .zero
                .iter()
                .any(|q| p.exact_div(q).ok().flatten().is_some())
            || {
                let r = self.reduction.reduce(p);
                r.is_zero()
                    || self
                        .reduction
                        .remaining
                        .iter()
                        .any(|q| !q.is_zero() && r.exact_div(q).ok().flatten().is_some())
            }
    }

    // Dividing a test by a factor requires its own nonzero witness.
    // In particular a common x or y in an augmented row is not enough.
    fn known_factor(&self, p: &P) -> bool {
        !p.is_zero()
            && (p.as_constant().is_some()
                || self
                    .nonzero
                    .iter()
                    .any(|q| q.exact_div(p).ok().flatten().is_some()))
    }

    fn strip(&self, p: &P) -> P {
        if p.is_zero() {
            return p.clone();
        }
        let mut part = p.clone();
        let vars = p
            .terms()
            .keys()
            .next()
            .into_iter()
            .flat_map(|m| m.keys())
            .map(|x| P::var(x.clone()))
            .filter(|v| self.known_factor(v));
        for q in self.nonzero.iter().cloned().chain(vars) {
            while let Ok(Some(r)) = part.exact_div(&q) {
                part = r;
            }
        }
        part
    }

    pub(super) fn nonzero(&self, p: &P) -> bool {
        if self.known_factor(p) {
            return true;
        }
        // A substitution can hide an immediate sign witness, e.g.
        // b^2+1 becomes a^2-4a+5. Test the original form first.
        let raw = self.strip(p);
        if self.certified_nonzero(&raw) {
            return true;
        }
        let reduced = self.strip(&self.reduction.reduce(p));
        (reduced != raw && self.certified_nonzero(&reduced))
            || self.reduction.excludes_zero(&reduced)
    }

    fn certified_nonzero(&self, reduced: &P) -> bool {
        if self.known_factor(reduced) {
            return true;
        }
        // Like-signed even terms cannot cancel over the reals. At least
        // one of them must be nonzero on this entire branch.
        reduced.even_form_sign().is_some()
            && reduced
                .terms()
                .keys()
                .any(|m| m.keys().all(|v| self.known_factor(&P::var(v.clone()))))
    }

    pub(super) fn split(&self, p: &P) -> Decision {
        let reduced = self.strip(p);
        // Specialize a common parameter at zero before splitting the
        // remaining polynomial. This keeps the leading-coefficient drop.
        if let Some(m) = reduced.terms().keys().next()
            && let Some(v) = m
                .keys()
                .find(|v| reduced.terms().keys().all(|q| q.contains_key(*v)))
        {
            return Decision::Split(P::var(v.clone()));
        }
        Decision::Split(reduced)
    }
}
