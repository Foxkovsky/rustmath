use super::form::{and, charge, number, or};
use crate::{Budget, Certificate, Error, Result, present};
use math_cert::real::{Cell, Location, Point};

pub(super) fn endpoint(point: &Point, b: &mut Budget) -> Result<String> {
    let Point::Rational { value } = point else {
        return Err(Error::Unsupported(
            "Lean export requires explicit rational endpoints",
        ));
    };
    Ok(number(&present::coefficient(value, b)?))
}

pub(super) fn sample(c: &Certificate, index: usize, b: &mut Budget) -> Result<String> {
    match &c.report.cells[index].location {
        Location::Interior { sample } => Ok(number(&present::coefficient(sample, b)?)),
        Location::Boundary { index } => endpoint(&c.witness.points[*index], b),
    }
}

pub(super) fn set(c: &Certificate, test: impl Fn(&Cell) -> bool, b: &mut Budget) -> Result<String> {
    let mut result = String::from("False");
    for (first, last) in present::runs(&c.report.cells, test, b)? {
        let condition = if first == last && first % 2 == 1 {
            let value = endpoint(&c.witness.points[first / 2], b)?;
            format!("(x = {value})")
        } else {
            let lower = match first {
                0 => "True".into(),
                i => {
                    let relation = if i % 2 == 0 { "<" } else { "≤" };
                    let value = endpoint(&c.witness.points[(i - 1) / 2], b)?;
                    format!("({value} {relation} x)")
                }
            };
            let upper = if last + 1 == c.report.cells.len() {
                "True".into()
            } else {
                let relation = if last % 2 == 0 { "<" } else { "≤" };
                let value = endpoint(&c.witness.points[last / 2], b)?;
                format!("(x {relation} {value})")
            };
            and(&lower, &upper)
        };
        result = or(&result, &condition);
        charge(result.len(), b)?;
    }
    Ok(result)
}
