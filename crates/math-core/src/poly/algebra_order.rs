//! Untrusted real-line search for legacy ASTs. Replay reconstructs both
//! scalar programs from the original expressions before checking the cover.

use math_algebra::{Boundary, Poly, cover};
use math_cert::real::{Op, Point, Program, Request, Term, Witness};
use math_kernel::{Budget, Builder, Expr, Limits, op};

fn head(op: Op) -> Option<&'static str> {
    Some(match op {
        Op::Add => op::ADD,
        Op::Multiply => op::MUL,
        Op::Negate => op::NEG,
        Op::Divide => op::DIV,
        Op::Power => op::POW,
        Op::Sqrt => op::SQRT,
        Op::Root => op::ROOT,
        Op::Ln => op::LN,
        Op::Log => op::LOG,
        Op::Abs => op::ABS,
        _ => return None,
    })
}

fn expression(program: &Program, b: &mut Budget) -> Option<Expr> {
    let mut a = Builder::new().ok()?;
    let mut values = Vec::with_capacity(program.terms.len());
    for term in &program.terms {
        let v = match term {
            Term::Variable { name } => a.user(name, b).ok()?,
            Term::Number { decimal } => a.number(decimal, b).ok()?,
            Term::Apply { op, args } => {
                let args = args
                    .iter()
                    .map(|&i| values.get(i as usize).copied())
                    .collect::<Option<Vec<_>>>()?;
                a.call(head(*op)?, &args, b).ok()?
            }
            Term::Reals => return None,
        };
        values.push(v);
    }
    a.freeze(values.pop()?).ok()
}

fn coefficients(p: &Poly) -> Vec<String> {
    p.coefficients().iter().map(ToString::to_string).collect()
}

pub(crate) fn propose(request: &Request) -> Option<Witness> {
    let [a, b] = request.inputs.as_slice() else {
        return None;
    };
    let budget = &mut Budget::new(Limits::MOBILE);
    let lhs = expression(a, budget)?;
    let rhs = expression(b, budget)?;
    let axis = cover(&lhs, Some(&rhs), &[], &request.variable, budget).ok()?;
    let points = axis
        .roots
        .into_iter()
        .map(|r| match r {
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
                polynomial: coefficients(&polynomial),
            },
        })
        .collect();
    let power_images = axis
        .power_images
        .into_iter()
        .map(|p| math_cert::real::PowerImage {
            index: p.index,
            source: coefficients(&p.source),
            image: coefficients(&p.image),
            separators: p.separators.iter().map(ToString::to_string).collect(),
        })
        .collect();
    Some(Witness {
        power_relations: axis.power_relations,
        quadratics: axis
            .quadratics
            .into_iter()
            .map(|q| math_cert::real::QuadraticHint {
                a: q.a.to_string(),
                b: q.b.to_string(),
                d: q.d,
                power: q.power,
            })
            .collect(),
        levels: axis.levels.iter().map(ToString::to_string).collect(),
        scales: axis.scales.iter().map(ToString::to_string).collect(),
        power_images,
        basis: coefficients(&axis.basis),
        points,
    })
}
