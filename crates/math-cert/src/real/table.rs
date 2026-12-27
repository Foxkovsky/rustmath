//! Truth, definedness, directional implication and completeness are distinct.

use super::{
    Cell, Decision, Goal, Meter, Order, Program, Report, Result, State,
    basis::{Line, SignDomain},
    expression::{Value, read},
    section::Axis,
};
use crate::CertError;
use State::{Absent, Defined, True, Undefined};

pub(super) fn order(s: Option<i8>) -> Order {
    match s {
        None => Order::Unavailable,
        Some(0) => Order::Zero,
        Some(n) if n > 0 => Order::Positive,
        _ => Order::Negative,
    }
}

fn states(
    inputs: &[Value],
    goal: Goal,
    line: &Line,
    m: &mut Meter<'_>,
) -> Result<Vec<(State, State, Order)>> {
    use Value::{Predicate, Scalar};
    let none = Order::Unavailable;
    let states = match (goal, inputs) {
        (Goal::Solve, [Predicate(p)]) => p.iter().map(|x| (*x, Absent, none)).collect(),
        (Goal::Sign, [Scalar(x)]) => x
            .signs(line, m)?
            .into_iter()
            .map(|s| {
                (
                    if s.is_some() { Defined } else { Undefined },
                    Absent,
                    order(s),
                )
            })
            .collect(),
        (Goal::Strict | Goal::Common | Goal::Derivative, [Scalar(a), Scalar(b)]) => a
            .compare(b, line, m)?
            .into_iter()
            .map(|s| {
                let x = if s.left { Defined } else { Undefined };
                let y = if s.right { Defined } else { Undefined };
                (x, y, order((s.left && s.right).then_some(s.difference)))
            })
            .collect(),
        (
            Goal::Strict | Goal::Common | Goal::Solutions | Goal::Implies,
            [Predicate(a), Predicate(b)],
        ) => a.iter().zip(b).map(|(x, y)| (*x, *y, none)).collect(),
        _ => return Err(CertError::ProblemConclusionMismatch),
    };
    Ok(states)
}

fn agrees(goal: Goal, cell: &Cell) -> bool {
    match goal {
        Goal::Solve | Goal::Sign => true,
        Goal::Solutions => (cell.left == True) == (cell.right == True),
        Goal::Implies => cell.left != True || cell.right == True,
        Goal::Common if !cell.left.is_defined() || !cell.right.is_defined() => true,
        Goal::Strict | Goal::Common | Goal::Derivative => {
            cell.left == cell.right && (cell.left != Defined || cell.order == Order::Zero)
        }
    }
}

fn decide(goal: Goal, cells: &[Cell]) -> Decision {
    let mut admitted = false;
    let mut common = false;
    let mut source = false;
    for (i, c) in cells.iter().enumerate().filter(|(_, c)| c.admitted) {
        admitted = true;
        source |= c.left.is_defined();
        common |= c.left.is_defined() && c.right.is_defined();
        if !agrees(goal, c) {
            return Decision::Counterexample { cell: i };
        }
    }
    if !admitted {
        Decision::InconsistentAssumptions
    } else if goal == Goal::Derivative && !source {
        Decision::EmptyDerivativeDomain
    } else if goal == Goal::Common && !common {
        Decision::NoCommonDomain
    } else {
        Decision::Established
    }
}

pub(super) fn admitted(
    premises: &[Program],
    axis: &Axis<'_>,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Vec<bool>> {
    let mut admitted = axis.mask(line, m)?;
    for assumption in premises {
        let Value::Predicate(test) = read(assumption, axis, line, m, false)? else {
            return Err(CertError::UnexpectedSideConditions);
        };
        for (ok, v) in admitted.iter_mut().zip(test) {
            *ok &= v == True;
        }
    }
    Ok(admitted)
}

pub(super) fn evaluate(
    goal: Goal,
    inputs: &[Program],
    premises: &[Program],
    axis: &Axis<'_>,
    line: &Line,
    m: &mut Meter<'_>,
) -> Result<Report> {
    let arity = if matches!(goal, Goal::Solve | Goal::Sign) {
        1
    } else {
        2
    };
    if inputs.len() != arity {
        return Err(CertError::InvalidTargetArity);
    }
    m.pay(line.len(), line.len().saturating_mul(2 * size_of::<Cell>()))?;
    let admitted = admitted(premises, axis, line, m)?;
    let inputs = inputs
        .iter()
        .enumerate()
        .map(|(i, p)| read(p, axis, line, m, i == 0 && goal == Goal::Derivative))
        .collect::<Result<Vec<_>>>()?;
    let states = states(&inputs, goal, line, m)?;
    if states.len() != line.len() {
        return Err(CertError::CompletenessUnproved);
    }
    let cells = line
        .locations()
        .zip(admitted)
        .zip(states)
        .map(|((location, admitted), (left, right, order))| Cell {
            location,
            admitted,
            left,
            right,
            order,
        })
        .collect::<Vec<_>>();
    let decision = decide(goal, &cells);
    Ok(Report { decision, cells })
}
