//! Resolve a mathematical rule argument once in its original branch.
//! The proof uses the expression. Its public submission uses expanded LaTeX.
use crate::{
    Budget, Error, Expr, Reason, Result, Session, Submission, latex,
    space::{Evidence, Space},
};

pub(crate) struct Rule {
    pub name: Reason,
    pub(crate) argument: Option<Expr>,
}

impl Rule {
    pub(crate) fn read(
        space: &impl Space,
        scope: &Session,
        reason: Option<&Reason>,
        b: &mut Budget,
    ) -> Result<Option<Self>> {
        let Some(reason) = reason else {
            return Ok(None);
        };
        let mut argument = None;
        let mut expand = |s: &str| -> Result<_> {
            let x = space.read(scope, s, b)?;
            let text = latex(&x, b)?;
            // The step and its parent graph can each retain the rule.
            b.reserve(text.len().saturating_mul(2))?;
            argument = Some(x);
            Ok(text)
        };
        let name = match reason {
            Reason::Add { term } => Reason::Add {
                term: expand(term)?,
            },
            Reason::Multiply { factor } => Reason::Multiply {
                factor: expand(factor)?,
            },
            Reason::Divide { divisor } => Reason::Divide {
                divisor: expand(divisor)?,
            },
            other => other.clone(),
        };
        Ok(Some(Self { name, argument }))
    }

    pub(super) fn argument(&self) -> Result<Expr> {
        self.argument
            .clone()
            .ok_or(Error::Invariant("reason argument missing"))
    }
}

pub(super) fn submission(
    statement: &impl Evidence,
    rule: Option<&Rule>,
    b: &mut Budget,
) -> Result<Box<Submission>> {
    let q = statement.query()?;
    let right = q.right.ok_or(Error::Invariant("missing step operand"))?;
    b.reserve(size_of::<Submission>() + q.left.len() + right.len())?;
    Ok(Box::new(Submission::Step {
        goal: q.goal,
        left: q.left.into(),
        right: right.into(),
        reason: rule.map(|r| r.name.clone()),
    }))
}
