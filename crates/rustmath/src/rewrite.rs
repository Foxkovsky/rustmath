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
    goal: Goal,
    domain: Checked,
    equality: Option<Checked>,
    guards: Vec<String>,
}

impl RewriteCheck {
    /// Value comparison used after establishing the domain.
    pub fn goal(&self) -> Goal {
        self.goal
    }

    /// Source domain versus domain of the proposed value with all guards.
    pub fn domain_check(&self) -> &Checked {
        &self.domain
    }
    /// Strict value or derivative check under the guards. Absent for an empty source domain
    /// or when the proposed guards already failed.
    pub fn equality_check(&self) -> Option<&Checked> {
        self.equality.as_ref()
    }
    pub fn status(&self) -> Status {
        if self.goal == Goal::Derivative
            && self.equality.is_none()
            && self.domain.conclusion().status == Status::Certified
        {
            return Status::Unknown;
        }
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
        self.normal_form(Goal::Strict, source, b)
    }

    /// Differentiate over the original rational domain. Evidence for
    /// domain preservation and the derivative can be replayed separately.
    pub fn differentiate(&self, source: &str, b: &mut Budget) -> Result<RewriteCheck> {
        self.normal_form(Goal::Derivative, source, b)
    }

    fn normal_form(&self, goal: Goal, source: &str, b: &mut Budget) -> Result<RewriteCheck> {
        let input = self.interpret(source, b)?;
        self.normalize(goal, input, b)
    }

    pub(crate) fn normalize(
        &self,
        goal: Goal,
        input: Expr,
        b: &mut Budget,
    ) -> Result<RewriteCheck> {
        let variable = self.target(std::slice::from_ref(&input), b)?;
        let mut fraction = math_algebra::reduce(&input, &variable, b)?;
        if goal == Goal::Derivative {
            fraction = fraction.derivative(b)?;
        }
        let candidate = fraction.value_expr(&variable, b)?;
        let guards = fraction.restrictions(&variable, b)?;
        let checked = self.rewrite(goal, input, candidate, guards, b)?;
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
        self.guarded(Goal::Strict, source, value, guards, b)
    }

    /// A guarded candidate is a partial function. Its domain must match
    /// the original before any of the proposed guards can be assumed.
    pub fn check_derivative(
        &self,
        source: &str,
        candidate: &str,
        guards: &[&str],
        b: &mut Budget,
    ) -> Result<RewriteCheck> {
        self.guarded(Goal::Derivative, source, candidate, guards, b)
    }

    fn guarded(
        &self,
        goal: Goal,
        source: &str,
        value: &str,
        guards: &[&str],
        b: &mut Budget,
    ) -> Result<RewriteCheck> {
        let input = self.interpret(source, b)?;
        let candidate = self.interpret(value, b)?;
        let guards = guards
            .iter()
            .map(|s| self.interpret(s, b))
            .collect::<Result<Vec<_>>>()?;
        self.rewrite(goal, input, candidate, guards, b)
    }

    fn rewrite(
        &self,
        goal: Goal,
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
            Some(scoped.prove(goal, &[input, candidate], b)?)
        } else {
            None
        };
        let guards = guards
            .iter()
            .map(|x| latex(x, b))
            .collect::<std::result::Result<_, _>>()?;
        Ok(RewriteCheck {
            goal,
            domain,
            equality,
            guards,
        })
    }
}
