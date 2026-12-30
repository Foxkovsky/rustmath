//! Translate the original graph without using normalized polynomials.
//! Only declarative input operations cross the replay boundary.

use crate::{Budget, Error, Expr, Goal, Interpretation, Result, Session};
use math_algebra::{Boundary, Partition, Q};
use math_cert::real::{self, Mode, Op, Point, Program, Request, Witness};
use math_kernel::{Namespace, Term, op};
use std::collections::HashMap;

fn operator(name: &str) -> Result<Op> {
    Ok(match name {
        op::ADD => Op::Add,
        op::SUB => Op::Subtract,
        op::NEG => Op::Negate,
        op::MUL => Op::Multiply,
        op::DIV => Op::Divide,
        op::POW => Op::Power,
        op::SQRT => Op::Sqrt,
        op::ROOT => Op::Root,
        op::LN => Op::Ln,
        op::LOG => Op::Log,
        op::ABS => Op::Abs,
        op::EQ => Op::Equal,
        op::NE => Op::NotEqual,
        op::LT => Op::Less,
        op::LE => Op::LessEqual,
        op::GT => Op::Greater,
        op::GE => Op::GreaterEqual,
        op::AND => Op::And,
        op::OR => Op::Or,
        op::NOT => Op::Not,
        op::IMPLIES => Op::Implies,
        op::IFF => Op::Equivalent,
        op::IN => Op::Element,
        op::REQUIRE => Op::Require,
        "System" => Op::System,
        op::MATRIX => Op::Matrix,
        op::LIST => Op::List,
        _ => {
            return Err(Error::Unsupported(
                "no independent real-line rule for this operation",
            ));
        }
    })
}

pub(crate) fn predicate(x: &Expr) -> bool {
    let mut root = x.root();
    while let Some((op::REQUIRE, [body, ..])) = x.system_call(root) {
        root = *body;
    }
    x.system_call(root).is_some_and(|(op, _)| {
        op::is_relation(op)
            || matches!(
                op,
                op::AND | op::OR | op::NOT | op::IMPLIES | op::IFF | "System"
            )
    })
}

pub(crate) fn program(x: &Expr, b: &mut Budget) -> Result<Program> {
    use real::Term as T;
    let order = x.postorder(b)?;
    b.reserve(order.len().saturating_mul(64 + size_of::<T>()))?;
    let mut indices = HashMap::with_capacity(order.len());
    let mut terms = Vec::with_capacity(order.len());
    for id in order {
        b.work(1)?;
        let term = match x.term(id)? {
            Term::Number(text) => {
                b.reserve(text.len())?;
                T::Number {
                    decimal: text.to_string(),
                }
            }
            Term::Symbol(Namespace::User, text) => {
                b.reserve(text.len())?;
                T::Variable {
                    name: text.to_string(),
                }
            }
            Term::Symbol(Namespace::System, s) if s.as_ref() == op::REALS => T::Reals,
            Term::Symbol(Namespace::System, _) => continue,
            Term::Apply { head, args } => {
                let name = x
                    .term(*head)?
                    .as_system()
                    .ok_or(Error::Unsupported("unresolved function"))?;
                b.work(args.len() as u64)?;
                b.reserve(args.len().saturating_mul(size_of::<u32>()))?;
                let args = args
                    .iter()
                    .map(|arg| {
                        indices
                            .get(arg)
                            .copied()
                            .ok_or(Error::Unsupported("unsupported constant"))
                    })
                    .collect::<Result<Vec<_>>>()?;
                T::Apply {
                    op: operator(name)?,
                    args,
                }
            }
        };
        let index = u32::try_from(terms.len()).map_err(|_| Error::Invalid("program too large"))?;
        indices.insert(id, index);
        terms.push(term);
    }
    if !indices.contains_key(&x.root()) {
        return Err(Error::Unsupported("unrecognized expression head"));
    }
    Ok(Program { terms })
}

pub(crate) fn mode(session: &Session) -> Mode {
    match session.context.mode() {
        Interpretation::School => Mode::School,
        Interpretation::Programmable => Mode::Programmable,
    }
}

pub(crate) fn request(
    session: &Session,
    goal: Goal,
    xs: &[Expr],
    b: &mut Budget,
) -> Result<Request> {
    let mode = mode(session);
    let inputs = inputs(goal, xs, b)?;
    let assumptions = assumptions(session, b)?;
    let variable = session.target(xs, b)?.to_string();
    Ok(Request {
        mode,
        goal,
        variable,
        inputs,
        assumptions,
    })
}

pub(crate) fn inputs(goal: Goal, xs: &[Expr], b: &mut Budget) -> Result<Vec<Program>> {
    match (goal, xs) {
        (Goal::Solve, [x]) if predicate(x) => {}
        (Goal::Sign, [x]) if !predicate(x) => {}
        (Goal::Derivative, [x, y]) if !predicate(x) && !predicate(y) => {}
        (Goal::Solutions | Goal::Implies, [x, y]) if predicate(x) && predicate(y) => {}
        (Goal::Strict | Goal::Common, [x, y]) if predicate(x) == predicate(y) => {}
        _ => {
            return Err(Error::Invalid(
                "the number or kind of inputs does not match the goal",
            ));
        }
    }
    xs.iter().map(|x| program(x, b)).collect()
}

pub(crate) fn assumptions(session: &Session, b: &mut Budget) -> Result<Vec<Program>> {
    session
        .context
        .assumptions()
        .iter()
        .map(|x| program(x, b))
        .collect()
}

pub(crate) fn coefficients(values: &[Q], b: &mut Budget) -> Result<Vec<String>> {
    values
        .iter()
        .map(|q| {
            b.work(1)?;
            b.reserve(q.bits().saturating_add(size_of::<String>()))?;
            Ok(q.to_string())
        })
        .collect()
}

pub(crate) fn witness(partition: Partition, b: &mut Budget) -> Result<Witness> {
    let basis = coefficients(partition.basis.coefficients(), b)?;
    b.reserve(partition.roots.len().saturating_mul(size_of::<Point>()))?;
    let points = partition
        .roots
        .into_iter()
        .map(|root| {
            b.work(1)?;
            b.reserve(root.lower().bits().saturating_add(root.upper().bits()))?;
            Ok(match root {
                Boundary::Exact(q) => Point::Rational {
                    value: q.to_string(),
                },
                Boundary::Isolated {
                    lower,
                    upper,
                    polynomial,
                } => Point::Isolated {
                    lower: lower.to_string(),
                    upper: upper.to_string(),
                    polynomial: coefficients(polynomial.coefficients(), b)?,
                },
            })
        })
        .collect::<Result<_>>()?;
    b.reserve(
        partition
            .power_images
            .len()
            .saturating_mul(size_of::<real::PowerImage>()),
    )?;
    let power_images = partition
        .power_images
        .into_iter()
        .map(|p| {
            Ok(real::PowerImage {
                index: p.index,
                source: coefficients(p.source.coefficients(), b)?,
                image: coefficients(p.image.coefficients(), b)?,
                separators: coefficients(&p.separators, b)?,
            })
        })
        .collect::<Result<_>>()?;
    let quadratics = quadratic_hints(partition.quadratics, b)?;
    Ok(Witness {
        power_relations: partition.power_relations,
        quadratics,
        levels: coefficients(&partition.levels, b)?,
        scales: coefficients(&partition.scales, b)?,
        basis,
        points,
        power_images,
    })
}

fn quadratic_hints(
    values: Vec<math_algebra::QuadraticHint>,
    b: &mut Budget,
) -> Result<Vec<real::QuadraticHint>> {
    b.reserve(
        values
            .len()
            .saturating_mul(size_of::<real::QuadraticHint>()),
    )?;
    values
        .into_iter()
        .map(|q| {
            b.work(2)?;
            b.reserve(q.a.bits().saturating_add(q.b.bits()))?;
            Ok(real::QuadraticHint {
                a: q.a.to_string(),
                b: q.b.to_string(),
                d: q.d,
                power: q.power,
            })
        })
        .collect()
}
