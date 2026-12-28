//! Check a mathematical statement independently of a named justification.

mod rule;
use crate::{
    Budget, Checked, CheckedSection, Error, Expr, Goal, Query, Result, Section, Session, Status,
    Verdict,
    compose::{call, defined, fold, number, relation, reverse, zero_test},
    space::{Evidence, Space},
};
use math_kernel::op;
pub(crate) use rule::Rule;
use serde::{Deserialize, Serialize};

/// A precise claim about the transformation. Terms are LaTeX.
/// No free-text explanation can grant a verdict.
#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(tag = "rule", rename_all = "snake_case", deny_unknown_fields)]
pub enum Reason {
    SignTable {},
    Identity {},
    /// Both sides retain their individual values and domains.
    Simplify {},
    Swap {},
    Add {
        term: String,
    },
    Multiply {
        factor: String,
    },
    Divide {
        divisor: String,
    },
    Square {},
    RemoveSqrt {},
    RemoveAbs {},
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ReasonStatus {
    NotClaimed,
    Accepted,
    WrongForm,
    UnmetCondition,
    NotEstablished,
}

/// Separately replayable facts justifying application of a rule.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Obligation<P = Checked> {
    pub kind: &'static str,
    pub proof: P,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StepCheck<P = Checked> {
    submitted: Box<crate::Submission>,
    statement: P,
    reverse: bool,
    reason: ReasonStatus,
    obligations: Vec<Obligation<P>>,
}

impl<P: Verdict> StepCheck<P> {
    /// The expanded transformation and named reason bound by `export`.
    pub fn submission(&self) -> &crate::Submission {
        &self.submitted
    }

    pub fn statement(&self) -> &P {
        &self.statement
    }
    pub fn reason(&self) -> ReasonStatus {
        self.reason
    }
    pub fn obligations(&self) -> &[Obligation<P>] {
        &self.obligations
    }
    pub fn accepted(&self) -> bool {
        self.statement.status() == Status::Certified
            && matches!(
                self.reason,
                ReasonStatus::NotClaimed | ReasonStatus::Accepted
            )
    }
    pub fn needs_reverse_check(&self) -> bool {
        self.accepted() && self.reverse
    }
}

impl Session {
    pub fn verify_step(
        &self,
        query: Query<'_>,
        reason: Option<&Reason>,
        b: &mut Budget,
    ) -> Result<StepCheck> {
        verify(self, query, reason, b)
    }
}

impl Section {
    /// Verify the proposed transition, then each named justification
    /// on the same system and in the same coordinate order.
    pub fn verify_step(
        &self,
        query: Query<'_>,
        reason: Option<&Reason>,
        b: &mut Budget,
    ) -> Result<StepCheck<CheckedSection>> {
        verify(self, query, reason, b)
    }
}

pub(crate) fn verify<D: Space>(
    space: &D,
    query: Query<'_>,
    reason: Option<&Reason>,
    b: &mut Budget,
) -> Result<StepCheck<D::Proof>> {
    let scope = space.session();
    let mut inputs = vec![space.read(scope, query.left, b)?];
    if let Some(s) = query.right {
        inputs.push(space.read(scope, s, b)?);
    }
    let rule = Rule::read(space, scope, reason, b)?;
    // A named rule can supply the only free symbol of a constant comparison.
    let operands = inputs.len();
    inputs.extend(rule.as_ref().and_then(|r| r.argument.clone()));
    let mut local = scope.clone();
    local.variable = space.target_for(&inputs, b)?;
    step(
        space,
        &local,
        query.goal,
        &inputs[..operands],
        rule.as_ref(),
        b,
    )
}

pub(crate) fn step<D: Space>(
    space: &D,
    session: &Session,
    goal: Goal,
    xs: &[Expr],
    reason: Option<&Rule>,
    b: &mut Budget,
) -> Result<StepCheck<D::Proof>> {
    if goal == Goal::Derivative {
        return Err(Error::Invalid(
            "use a derivative query for a calculus claim",
        ));
    }
    let [from, to] = xs else {
        return Err(Error::Invalid("a step needs two expressions"));
    };
    let statement = space.establish(session, goal, xs, b)?;
    let reverse = goal == Goal::Implies
        && statement.cells().any(|(_, c)| {
            c.admitted && c.right == crate::State::True && c.left != crate::State::True
        });
    let mut audit = Audit {
        space,
        session,
        goal,
        obligations: Vec::new(),
    };
    let mut outcome = match reason {
        Some(rule) => audit.check(rule, from, to, b)?,
        None => ReasonStatus::NotClaimed,
    };
    if outcome == ReasonStatus::Accepted && statement.status() != Status::Certified {
        outcome = ReasonStatus::NotEstablished;
    }
    Ok(StepCheck {
        submitted: rule::submission(&statement, reason, b)?,
        statement,
        reverse,
        reason: outcome,
        obligations: audit.obligations,
    })
}

struct Audit<'a, D: Space> {
    space: &'a D,
    session: &'a Session,
    goal: Goal,
    obligations: Vec<Obligation<D::Proof>>,
}

struct Sides<'a> {
    op: &'a str,
    left: Expr,
    right: Expr,
}

impl<'a> Sides<'a> {
    fn read(value: &'a Expr) -> Result<Option<Self>> {
        Ok(relation(value)?.map(|(op, left, right)| Self { op, left, right }))
    }
    fn domain(&self, b: &mut Budget) -> Result<Expr> {
        let operands = [defined(&self.left, b)?, defined(&self.right, b)?];
        fold(op::AND, &operands, b)
    }
    fn equation(&self) -> bool {
        matches!(self.op, op::EQ | op::NE)
    }

    fn orient(&self, other: &Self) -> Option<bool> {
        if self.op == other.op {
            Some(false)
        } else if reverse(self.op) == other.op {
            Some(true)
        } else {
            None
        }
    }
}

fn form(ok: bool) -> ReasonStatus {
    if ok {
        ReasonStatus::Accepted
    } else {
        ReasonStatus::WrongForm
    }
}

impl<D: Space> Audit<'_, D> {
    fn check(
        &mut self,
        resolved: &Rule,
        from: &Expr,
        to: &Expr,
        b: &mut Budget,
    ) -> Result<ReasonStatus> {
        use Reason::*;
        let rule = &resolved.name;
        let a = match rule {
            SignTable {} => return Ok(ReasonStatus::Accepted),
            Identity {} => return Ok(form(from.structural_eq(to, b)?)),
            _ => match Sides::read(from)? {
                Some(a) => a,
                None => return Ok(ReasonStatus::WrongForm),
            },
        };
        if matches!(rule, RemoveSqrt {} | RemoveAbs {}) {
            return eliminate(rule, &a, to, b);
        }
        let Some(d) = Sides::read(to)? else {
            return Ok(ReasonStatus::WrongForm);
        };
        if matches!(rule, Swap {}) {
            return Ok(form(
                reverse(a.op) == d.op
                    && a.left.structural_eq(&d.right, b)?
                    && a.right.structural_eq(&d.left, b)?,
            ));
        }
        let Some(reversed) = a.orient(&d) else {
            return Ok(ReasonStatus::WrongForm);
        };
        if reversed && matches!(rule, Add { .. } | Simplify {}) {
            return Ok(ReasonStatus::WrongForm);
        }
        if matches!(rule, Simplify {}) {
            return self.check_sides(&a, &d, &Action::Keep, self.session, b);
        }
        let domain = a.domain(b)?;
        let operation = self.operation(resolved, &a, reversed, b)?;
        if let Some((label, test)) = operation.obligation {
            let proof =
                self.space
                    .establish(self.session, Goal::Implies, &[domain.clone(), test], b)?;
            let holds = proof.status() == Status::Certified;
            self.obligations.push(Obligation { kind: label, proof });
            if !holds {
                return Ok(ReasonStatus::UnmetCondition);
            }
        }
        // Side comparison is local to the source domain. For instance
        // squaring a radical can define a new value outside that domain.
        let scope = self.session.assuming_expr(domain, b)?;
        self.check_sides(&a, &d, &operation.action, &scope, b)
    }

    fn check_sides(
        &mut self,
        a: &Sides<'_>,
        d: &Sides<'_>,
        action: &Action,
        scope: &Session,
        b: &mut Budget,
    ) -> Result<ReasonStatus> {
        for (kind, old, new) in [
            ("left_side", &a.left, &d.left),
            ("right_side", &a.right, &d.right),
        ] {
            let expected = action.apply(old, b)?;
            let proof = self
                .space
                .establish(scope, Goal::Strict, &[expected, new.clone()], b)?;
            let outcome = proof.status();
            self.obligations.push(Obligation { kind, proof });
            match outcome {
                Status::Disproved => return Ok(ReasonStatus::WrongForm),
                Status::Unknown => return Ok(ReasonStatus::NotEstablished),
                Status::Certified => {}
            }
        }
        Ok(ReasonStatus::Accepted)
    }

    fn operation(
        &self,
        resolved: &Rule,
        a: &Sides<'_>,
        reversed: bool,
        b: &mut Budget,
    ) -> Result<Operation> {
        let forward = self.goal == Goal::Implies && a.op == op::EQ;
        let rule = &resolved.name;
        match rule {
            Reason::Add { .. } => {
                let t = resolved.argument()?;
                let obligation = Some(("defined_addend", defined(&t, b)?));
                Ok(Operation {
                    action: Action::Binary(op::ADD, t),
                    obligation,
                })
            }
            Reason::Multiply { .. } | Reason::Divide { .. } => {
                let t = resolved.argument()?;
                let div = matches!(rule, Reason::Divide { .. });
                let test = if !a.equation() {
                    if reversed {
                        ("negative_factor", zero_test(&t, op::LT, b)?)
                    } else {
                        ("positive_factor", zero_test(&t, op::GT, b)?)
                    }
                } else if div || !forward {
                    ("nonzero_factor", zero_test(&t, op::NE, b)?)
                } else {
                    ("defined_factor", defined(&t, b)?)
                };
                let head = if div { op::DIV } else { op::MUL };
                Ok(Operation {
                    action: Action::Binary(head, t),
                    obligation: Some(test),
                })
            }
            Reason::Square {} => {
                let both = |cmp, b: &mut Budget| {
                    let tests = [zero_test(&a.left, cmp, b)?, zero_test(&a.right, cmp, b)?];
                    fold(op::AND, &tests, b)
                };
                let obligation = if forward {
                    None
                } else if a.equation() {
                    let same = [both(op::GE, b)?, both(op::LE, b)?];
                    Some(("same_sign", fold(op::OR, &same, b)?))
                } else if reversed {
                    Some(("nonpositive_sides", both(op::LE, b)?))
                } else {
                    Some(("nonnegative_sides", both(op::GE, b)?))
                };
                Ok(Operation {
                    action: Action::Square,
                    obligation,
                })
            }
            _ => Err(Error::Invariant("unexpected operation on both sides")),
        }
    }
}

struct Operation {
    action: Action,
    obligation: Option<(&'static str, Expr)>,
}
enum Action {
    Keep,
    Binary(&'static str, Expr),
    Square,
}

impl Action {
    fn apply(&self, old: &Expr, b: &mut Budget) -> Result<Expr> {
        match self {
            Self::Keep => Ok(old.clone()),
            Self::Binary(op, term) => call(op, &[old, term], b),
            Self::Square => square(old, b),
        }
    }
}

fn square(x: &Expr, b: &mut Budget) -> Result<Expr> {
    match x.system_call(x.root()) {
        Some((op::SQRT, [arg])) => Ok(x.at(*arg)?),
        Some((op::ABS, [arg])) => call(op::POW, &[&x.at(*arg)?, &number("2", b)?], b),
        _ => call(op::POW, &[x, &number("2", b)?], b),
    }
}

/// Radical elimination has an exact output shape with a sign guard.
/// Normalization can be submitted as a separate sign-table step.
fn eliminate(rule: &Reason, sides: &Sides<'_>, to: &Expr, b: &mut Budget) -> Result<ReasonStatus> {
    let Some((required, _, expected)) = elimination(sides, b)? else {
        return Ok(ReasonStatus::WrongForm);
    };
    Ok(form(required == *rule && expected.structural_eq(to, b)?))
}

pub(crate) fn missing_sign(
    from: &Expr,
    to: &Expr,
    b: &mut Budget,
) -> Result<Option<(Reason, Expr)>> {
    let Some(sides) = Sides::read(from)? else {
        return Ok(None);
    };
    let Some((reason, body, expected)) = elimination(&sides, b)? else {
        return Ok(None);
    };
    Ok(body.structural_eq(to, b)?.then_some((reason, expected)))
}

fn elimination(sides: &Sides<'_>, b: &mut Budget) -> Result<Option<(Reason, Expr, Expr)>> {
    if sides.op != op::EQ {
        return Ok(None);
    }
    let x = &sides.left;
    let y = &sides.right;
    let Some((op, [arg])) = x.system_call(x.root()) else {
        return Ok(None);
    };
    let u = x.at(*arg)?;
    let (rule, equation) = match op {
        op::SQRT => {
            let square = call(op::POW, &[y, &number("2", b)?], b)?;
            (Reason::RemoveSqrt {}, call(op::EQ, &[&u, &square], b)?)
        }
        op::ABS => {
            let pos = call(op::EQ, &[&u, y], b)?;
            let neg = call(op::EQ, &[&u, &call(op::NEG, &[y], b)?], b)?;
            (Reason::RemoveAbs {}, call(op::OR, &[&pos, &neg], b)?)
        }
        _ => return Ok(None),
    };
    let expected = call(op::AND, &[&equation, &zero_test(y, op::GE, b)?], b)?;
    Ok(Some((rule, equation, expected)))
}
