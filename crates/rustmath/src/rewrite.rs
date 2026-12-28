//! Guarded rational rewrites. The domain check compares true sets before
//! the newly proposed conditions are assumed, preventing circular proofs.

use crate::{
    Budget, Checked, CheckedSection, Error, Expr, Goal, Result, Section, Session, State, Status,
    Verdict,
    compose::{defined, fold},
    latex,
    space::{Evidence, Space},
};
use math_kernel::op;

/// A value is returned only when both the domain and equality obligations
/// have passed and the source is defined somewhere in the current context.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RewriteCheck<P = Checked> {
    goal: Goal,
    domain: P,
    equality: Option<P>,
    guards: Vec<String>,
}

impl<P: Verdict> RewriteCheck<P> {
    /// Value comparison used after establishing the domain.
    pub fn goal(&self) -> Goal {
        self.goal
    }

    /// Source domain versus domain of the proposed value with all guards.
    pub fn domain_check(&self) -> &P {
        &self.domain
    }
    /// Strict value or derivative check under the guards. Absent for an empty source domain
    /// or when the proposed guards already failed.
    pub fn equality_check(&self) -> Option<&P> {
        self.equality.as_ref()
    }
    pub fn status(&self) -> Status {
        if self.goal == Goal::Derivative
            && self.equality.is_none()
            && self.domain.status() == Status::Certified
        {
            return Status::Unknown;
        }
        self.equality.as_ref().unwrap_or(&self.domain).status()
    }
    pub fn value(&self) -> Option<&str> {
        self.equality
            .as_ref()
            .filter(|p| p.status() == Status::Certified)
            .and_then(|p| p.right())
    }
    pub fn guards(&self) -> &[String] {
        &self.guards
    }
}

impl RewriteCheck {
    pub fn domain(&self) -> &str {
        self.domain
            .conclusion()
            .solutions
            .as_deref()
            .unwrap_or(r"\varnothing")
    }
}

impl Section {
    /// Compare the domain before assuming guards, then prove the value
    /// on the resulting section. A guard may not hide a missing point.
    pub fn check_rewrite(
        &self,
        source: &str,
        value: &str,
        guards: &[&str],
        b: &mut Budget,
    ) -> Result<RewriteCheck<CheckedSection>> {
        guarded(self, Goal::Strict, source, value, guards, b)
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
        let checked = rewrite(self, goal, input, candidate, guards, b)?;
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
        guarded(self, Goal::Strict, source, value, guards, b)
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
        guarded(self, Goal::Derivative, source, candidate, guards, b)
    }
}
pub(crate) fn guarded<D: Space>(
    space: &D,
    goal: Goal,
    source: &str,
    value: &str,
    guards: &[&str],
    b: &mut Budget,
) -> Result<RewriteCheck<D::Proof>> {
    let input = space.session().interpret(source, b)?;
    let candidate = space.session().interpret(value, b)?;
    let guards = guards
        .iter()
        .map(|s| space.session().interpret(s, b))
        .collect::<Result<Vec<_>>>()?;
    rewrite(space, goal, input, candidate, guards, b)
}

fn rewrite<D: Space>(
    space: &D,
    goal: Goal,
    input: Expr,
    candidate: Expr,
    guards: Vec<Expr>,
    b: &mut Budget,
) -> Result<RewriteCheck<D::Proof>> {
    let before = defined(&input, b)?;
    let mut after = vec![defined(&candidate, b)?];
    after.extend(guards.iter().cloned());
    let restricted = fold(op::AND, &after, b)?;
    let domain = space.establish(space.session(), Goal::Solutions, &[before, restricted], b)?;
    let inhabited = domain
        .cells()
        .any(|(_, c)| c.admitted && c.left == State::True);
    let equality = if domain.status() == Status::Certified && inhabited {
        let mut scoped = space.session().clone();
        for guard in &guards {
            scoped = scoped.assuming_expr(guard.clone(), b)?;
        }
        Some(space.establish(&scoped, goal, &[input, candidate], b)?)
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
