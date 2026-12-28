//! Proposals are untrusted. Recheck a changed step, guarded expression or
//! complete derivation with the same premises, target and direction.
use crate::{
    Budget, Chain, ChainCheck, ChainIssue, ChainRepair, Change, Error, Expr, Goal, Link, LinkCheck,
    Query, Reason, Result, Session, State, Status, StepCheck, StepRepair, Verdict,
    compose::{call, defined, fold, zero_test},
    latex,
    present::coefficient,
    space::{Evidence, Space},
};
use math_algebra::Poly;
use math_cert::real::{Location, Point};
use math_kernel::{Builder, op};

struct Proposal {
    kind: Change,
    right: String,
    reason: Reason,
}

/// Convert a single exact point to a predicate in the original variable.
/// An isolated real root uses its defining equation and open bracket.
fn at_point(x: &Expr, name: &str, point: &Point, include: bool, b: &mut Budget) -> Result<Expr> {
    let cmp = if include { op::EQ } else { op::NE };
    match point {
        Point::Rational { value } => {
            let at = coefficient(value, b)?.to_expr(b)?;
            call(cmp, &[x, &at], b)
        }
        Point::Isolated {
            polynomial,
            lower,
            upper,
        } => {
            let coeffs = polynomial
                .iter()
                .map(|c| coefficient(c, b))
                .collect::<Result<Vec<_>>>()?;
            if let [v, _] = coeffs.as_slice()
                && polynomial[1] == "1"
            {
                let at = v.neg().to_expr(b)?;
                return call(cmp, &[x, &at], b);
            }
            let p = Poly::from_coefficients(coeffs).to_expr(name, b)?;
            let lo = coefficient(lower, b)?.to_expr(b)?;
            let hi = coefficient(upper, b)?.to_expr(b)?;
            let terms = [
                zero_test(&p, op::EQ, b)?,
                call(op::GT, &[x, &lo], b)?,
                call(op::LT, &[x, &hi], b)?,
            ];
            let hit = fold(op::AND, &terms, b)?;
            if include {
                Ok(hit)
            } else {
                call(op::NOT, &[&hit], b)
            }
        }
    }
}

#[derive(Default)]
struct Corrections {
    include: Vec<Expr>,
    exclude: Vec<Expr>,
}

impl Corrections {
    fn new(check: &impl Evidence, b: &mut Budget) -> Result<Option<Self>> {
        let goal = check.query()?.goal;
        let mut edits = Self::default();
        for (chart, cell) in check.cells().filter(|(_, v)| v.admitted) {
            b.work(1)?;
            let lost = cell.left == State::True && cell.right != State::True;
            let extra = cell.left != State::True && cell.right == State::True;
            if !lost && !(extra && goal == Goal::Solutions) {
                continue;
            }
            let Location::Boundary { index } = cell.location else {
                // A sample from an interval cannot stand for a missing case.
                return Ok(None);
            };
            let vector = check.boundary(chart, index, b)?;
            let names = check.names();
            if vector.len() != names.len() {
                return Err(Error::Invariant("incomplete point"));
            }
            b.reserve(names.len().saturating_mul(size_of::<Expr>()))?;
            let mut tests = Vec::with_capacity(names.len());
            for (name, value) in names.iter().zip(vector) {
                let mut builder = Builder::new()?;
                let symbol = builder.user(name, b)?;
                let x = builder.freeze(symbol)?;
                tests.push(at_point(&x, name, &value.point(b)?, lost, b)?);
            }
            // Adding a point fixes every coordinate. Removing it keeps
            // any point that differs in at least one coordinate.
            b.reserve(2 * size_of::<Expr>())?;
            if lost {
                edits.include.push(fold(op::AND, &tests, b)?)
            } else {
                edits.exclude.push(fold(op::OR, &tests, b)?)
            }
        }
        Ok(Some(edits))
    }

    fn apply(mut self, right: Expr, b: &mut Budget) -> Result<Option<Proposal>> {
        let kind = match (self.include.is_empty(), self.exclude.is_empty()) {
            (false, false) => Change::CorrectSolutions,
            (false, true) => Change::AddMissingSolutions,
            (true, false) => Change::RemoveExtraSolutions,
            _ => return Ok(None),
        };
        let mut value = right;
        if !self.exclude.is_empty() {
            self.exclude.insert(0, value);
            value = fold(op::AND, &self.exclude, b)?;
        }
        if !self.include.is_empty() {
            self.include.insert(0, value);
            value = fold(op::OR, &self.include, b)?;
        }
        Ok(Some(Proposal {
            kind,
            right: latex(&value, b)?,
            reason: Reason::SignTable {},
        }))
    }
}

fn proposal(s: &Session, check: &impl Evidence, b: &mut Budget) -> Result<Option<Proposal>> {
    let claim = check.query()?;
    let Some(right) = claim.right else {
        return Ok(None);
    };
    match check.status() {
        Status::Certified => Ok(Some(Proposal {
            kind: Change::ReplaceReason,
            right: right.to_string(),
            reason: Reason::SignTable {},
        })),
        Status::Disproved if matches!(claim.goal, Goal::Solutions | Goal::Implies) => {
            let right = s.parse(right, b)?;
            if claim.goal == Goal::Solutions
                && let Some((reason, expr)) =
                    crate::step::missing_sign(&s.parse(claim.left, b)?, &right, b)?
            {
                return Ok(Some(Proposal {
                    kind: Change::RestoreSignCondition,
                    right: latex(&expr, b)?,
                    reason,
                }));
            }
            let Some(changes) = Corrections::new(check, b)? else {
                return Ok(None);
            };
            changes.apply(right, b)
        }
        _ => Ok(None),
    }
}

// A captured free variable may now name a different global value.
// Reinterpreting a proposed edit in that snapshot would be unsound.
fn shadowed(s: &Session, proof: &impl Evidence) -> bool {
    proof
        .names()
        .iter()
        .any(|name| s.context.binding(name).is_some())
}

pub(crate) fn step<D: Space>(
    space: &D,
    original: &StepCheck<D::Proof>,
    b: &mut Budget,
) -> Result<Option<StepRepair<D::Proof>>> {
    let s = space.session();
    let proof = original.statement();
    if shadowed(s, proof) {
        return Ok(None);
    }
    let claim = proof.query()?;
    if let Some(p) = proposal(s, proof, b)? {
        let q = Query::compare(claim.goal, claim.left, &p.right);
        let check = crate::step::verify(space, q, Some(&p.reason), b)?;
        return Ok(check.accepted().then(|| StepRepair::Replacement {
            change: p.kind,
            right: p.right,
            reason: p.reason,
            check: Box::new(check),
        }));
    }
    if claim.goal != Goal::Strict || proof.status() != Status::Disproved {
        return Ok(None);
    }
    // A guard may only remove new points. No guard can restore a
    // lost domain point or correct a wrong value on the common domain.
    let mut extended = false;
    for (_, cell) in proof.cells().filter(|(_, c)| c.admitted) {
        if cell.left.is_defined() && (!cell.right.is_defined() || cell.order != crate::Order::Zero)
        {
            return Ok(None);
        }
        extended |= !cell.left.is_defined() && cell.right.is_defined();
    }
    let Some(right) = claim.right.filter(|_| extended) else {
        return Ok(None);
    };
    let input = s.parse(claim.left, b)?;
    if crate::bind::predicate(&input) {
        return Ok(None);
    }
    let guards = if let [variable] = proof.names() {
        match math_algebra::reduce(&input, variable, b) {
            Ok(f) => f.restrictions(variable, b)?,
            Err(math_algebra::Error::Unsupported(_)) => vec![defined(&input, b)?],
            Err(e) => return Err(e.into()),
        }
    } else {
        vec![defined(&input, b)?]
    };
    let guards = guards
        .iter()
        .map(|g| latex(g, b))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let inputs = guards.iter().map(String::as_str).collect::<Vec<_>>();
    let check = crate::rewrite::guarded(space, Goal::Strict, claim.left, right, &inputs, b)?;
    Ok(check
        .value()
        .is_some()
        .then(|| StepRepair::Guarded(Box::new(check))))
}

pub(crate) fn chain<D: Space>(
    space: &D,
    submitted: &Chain,
    original: &ChainCheck<D::Proof>,
    b: &mut Budget,
) -> Result<Option<ChainRepair<D::Proof>>> {
    let s = space.session();
    if shadowed(s, original.endpoint()) {
        return Ok(None);
    }
    let mut proposed = submitted.clone();
    let change = match original.issue() {
        Some(ChainIssue::InvalidLink { node }) => {
            let Some(LinkCheck::Step(s)) = original.links().get(node - 1) else {
                return Ok(None);
            };
            let Some(Link::Step { to, reason, .. }) = proposed.steps.get_mut(node - 1) else {
                return Ok(None);
            };
            let Some(p) = proposal(space.session(), s.statement(), b)? else {
                return Ok(None);
            };
            *to = p.right;
            *reason = Some(p.reason);
            p.kind
        }
        Some(ChainIssue::MissingCase { parent }) => {
            let Some(case) = original.cases().iter().find(|c| c.parent == parent) else {
                return Ok(None);
            };
            let Some(edits) = Corrections::new(&case.coverage, b)? else {
                return Ok(None);
            };
            if edits.include.is_empty() {
                return Ok(None);
            }
            let points = latex(&fold(op::OR, &edits.include, b)?, b)?;
            proposed.steps.push(Link::Step {
                from: parent,
                when: Some(points.clone()),
                to: points,
                goal: Some(Goal::Solutions),
                reason: Some(Reason::SignTable {}),
            });
            Change::AddCase
        }
        Some(ChainIssue::UnjustifiedAnswer {}) if !submitted.steps.is_empty() => {
            let Some(assembly) = original.assembly() else {
                return Ok(None);
            };
            if assembly.status() != Status::Disproved {
                return Ok(None);
            }
            proposed.answer = Some(assembly.query()?.left.to_owned());
            Change::AssembleAnswer
        }
        _ => return Ok(None),
    };
    let check = crate::chain::verify(space, &proposed, b)?;
    Ok(check.accepted().then_some(ChainRepair {
        change,
        proposed,
        check,
    }))
}
