//! Guarded rational rewrites. The domain check compares true sets before
//! the newly proposed conditions are assumed, preventing circular proofs.

use crate::{
    Budget, Checked, Error, Expr, Goal, Result, Session, State, Status,
    compose::{defined, fold},
    latex,
};
use math_kernel::op;

/// A value is returned only when both the domain and equality obligations
/// have passed and the source is defined somewhere in the current context.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RewriteCheck {
    domain: Checked,
    equality: Option<Checked>,
    guards: Vec<String>,
}

impl RewriteCheck {
    /// Source domain versus domain of the proposed value with all guards.
    pub fn domain_check(&self) -> &Checked {
        &self.domain
    }
    /// Strict equality under the guards. Absent for an empty source domain
    /// or when the proposed guards already failed.
    pub fn equality_check(&self) -> Option<&Checked> {
        self.equality.as_ref()
    }
    pub fn status(&self) -> Status {
        self.equality
            .as_ref()
            .unwrap_or(&self.domain)
            .conclusion()
            .status
    }
    pub fn domain(&self) -> &str {
        self.domain
            .conclusion()
            .solutions
            .as_deref()
            .unwrap_or(r"\varnothing")
    }
    pub fn value(&self) -> Option<&str> {
        self.equality
            .as_ref()
            .filter(|p| p.conclusion().status == Status::Certified)
            .and_then(|p| p.statement().right.as_deref())
    }
    pub fn guards(&self) -> &[String] {
        &self.guards
    }
}

impl Session {
    /// Normalize a rational function. Keep exclusions even if a denominator
    /// disappears entirely from the displayed value.
    pub fn simplify(&self, source: &str, b: &mut Budget) -> Result<RewriteCheck> {
        let input = self.parse(source, b)?;
        let variable = self.target(std::slice::from_ref(&input), b)?;
        let fraction = math_algebra::reduce(&input, &variable, b)?;
        let candidate = fraction.value_expr(&variable, b)?;
        let guards = fraction.restrictions(&variable, b)?;
        let checked = self.rewrite(input, candidate, guards, b)?;
        if checked.status() == Status::Disproved {
            return Err(Error::Invariant("normalization failed independent replay"));
        }
        Ok(checked)
    }

    /// Check a proposed conditional rewrite. Adding guards that discard
    /// points of the original domain invalidates the transformation.
    pub fn check_rewrite(
        &self,
        source: &str,
        value: &str,
        guards: &[&str],
        b: &mut Budget,
    ) -> Result<RewriteCheck> {
        let input = self.parse(source, b)?;
        let candidate = self.parse(value, b)?;
        let guards = guards
            .iter()
            .map(|s| self.parse(s, b))
            .collect::<Result<Vec<_>>>()?;
        self.rewrite(input, candidate, guards, b)
    }

    fn rewrite(
        &self,
        input: Expr,
        candidate: Expr,
        guards: Vec<Expr>,
        b: &mut Budget,
    ) -> Result<RewriteCheck> {
        let before = defined(&input, b)?;
        let mut after = vec![defined(&candidate, b)?];
        after.extend(guards.iter().cloned());
        let restricted = fold(op::AND, &after, b)?;
        let domain = self.prove(Goal::Solutions, &[before, restricted], b)?;
        let inhabited = domain
            .certificate()
            .report
            .cells
            .iter()
            .any(|c| c.admitted && c.left == State::True);
        let equality = if domain.conclusion().status == Status::Certified && inhabited {
            let mut scoped = self.clone();
            for guard in &guards {
                scoped = scoped.assuming_expr(guard.clone(), b)?;
            }
            Some(scoped.prove(Goal::Strict, &[input, candidate], b)?)
        } else {
            None
        };
        let guards = guards
            .iter()
            .map(|x| latex(x, b))
            .collect::<std::result::Result<_, _>>()?;
        Ok(RewriteCheck {
            domain,
            equality,
            guards,
        })
    }
}
